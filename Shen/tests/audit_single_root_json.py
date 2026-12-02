#!/usr/bin/env python3
"""Finite Shen/Lean audit of the narrow decoded single-root fragment.

No theorem acceptance is produced and equality on this corpus is not an
executable-refinement proof. Run with LYNX_SHEN_HOST and LYNX_LAKE set.
"""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HOST = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
LAKE = os.environ.get("LYNX_LAKE", "lake")
LEAN = ROOT / "Lean"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


runner = load_module("lynx_runner", ROOT / "Shen/scripts/runner.py")
oracle_audit = load_module("oracle_audit", ROOT / "Shen/tests/audit_concurrent_oracle.py")


def corpus():
    source = json.loads((ROOT / "Shen/tests/fixtures/self_roundtrip.json").read_text())
    results = [("fixture", source)]

    def variant(name, change):
        request = copy.deepcopy(source)
        change(request)
        results.append((name, request))

    def body(request):
        return request["files"][0]["contents"][0]["body"]

    variant("different-result", lambda x: body(x)["body"]["body"]["cases"][0]["body"]["values"][0].update(value="done"))
    variant("different-pattern-deadlock", lambda x: body(x)["body"]["body"]["cases"][0]["pattern"].update(value="different"))
    variant("different-message", lambda x: body(x)["body"]["computation"]["args"][1].update(value="different"))
    variant("binder-mismatch", lambda x: body(x)["body"]["computation"]["args"][0].update(name=9))
    variant("negative-binder", lambda x: body(x)["vars"][0].update(name=-1))
    variant("self-purity", lambda x: body(x)["computation"].update(purity="pure"))
    variant("send-purity", lambda x: body(x)["body"]["computation"].update(purity="pure"))
    variant("send-module", lambda x: body(x)["body"]["computation"].update(module="Erlang.other"))
    variant("bad-guard", lambda x: body(x)["body"]["body"]["cases"][0]["guard"]["values"][0].update(value="false"))
    variant("bad-timeout", lambda x: body(x)["body"]["body"]["timeout"].update(value="zero"))
    variant("bad-after", lambda x: body(x)["body"]["body"]["after"]["values"][0].update(value="false"))
    variant("extra-clause", lambda x: body(x)["body"]["body"]["cases"].append(copy.deepcopy(body(x)["body"]["body"]["cases"][0])))
    variant("extra-field", lambda x: body(x)["body"]["computation"].update(extra=True))
    variant("forged-binder", lambda x: body(x)["body"]["body"]["cases"][0].update(vars=[{"kind": "var", "name": 3}]))
    variant("missing-body", lambda x: body(x)["body"].pop("body"))
    variant("wrong-module", lambda x: x["files"][0].update(module="Erlang.other"))
    variant("extra-definition", lambda x: x["files"][0]["contents"].append(copy.deepcopy(x["files"][0]["contents"][0])))
    return results


def shen_batch(requests, fuel):
    data = runner.json_data(requests).replace("(", "[").replace(")", "]")
    # The transport is [ja requests]; extract its array payload explicitly.
    expression = f'(do (set *hush* false) (pr (ca.json (sd.batch (hd (tl (lj.decode-json {data}))) {fuel}))))'
    command = [HOST, "eval", "-q", "-l", str(ROOT / "Shen/shen/codec.shen"),
               "-l", str(ROOT / "Shen/shen/concurrent.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_probe.shen"),
               "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
    output = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=60, check=True).stdout.strip().splitlines()[-1]
    result, end = json.JSONDecoder().raw_decode(output)
    while output[end:].strip():
        extra, consumed = json.JSONDecoder().raw_decode(output[end:].lstrip())
        if extra != result:
            raise AssertionError("unexpected extra Shen output")
        end = len(output) - len(output[end:].lstrip()) + consumed
    return result


def lean_batch(requests, fuel):
    with tempfile.TemporaryDirectory(prefix="lynx-json-audit-") as directory:
        file = Path(directory) / "requests.json"
        file.write_text(json.dumps(requests, ensure_ascii=True))
        result = subprocess.run([LAKE, "env", "lean", "--run", str(ROOT / "Shen/tests/single_root_oracle.lean"), str(file), str(fuel)],
                                cwd=LEAN, text=True, capture_output=True, timeout=90, check=True)
    return json.loads(result.stdout.strip().splitlines()[-1])


def numeric_lexeme_boundary():
    # Lean Json.getNat? accepts an exponent spelling such as 0e0, while the
    # runner's lossless transport marks it as jf and this Shen decoder accepts
    # only ji. This is a conservative executable mismatch, not parity.
    raw = (ROOT / "Shen/tests/fixtures/self_roundtrip.json").read_text()
    raw = raw.replace('"name":0', '"name":0e0')
    request = runner.read_json(raw)
    actual = shen_batch([request], 5)[0]
    with tempfile.TemporaryDirectory(prefix="lynx-json-numeric-") as directory:
        file = Path(directory) / "requests.json"
        file.write_text("[" + raw + "]")
        result = subprocess.run([LAKE, "env", "lean", "--run", str(ROOT / "Shen/tests/single_root_oracle.lean"), str(file), "5"],
                                cwd=LEAN, text=True, capture_output=True, timeout=90, check=True)
    expected = json.loads(result.stdout.strip().splitlines()[-1])[0]
    if actual != "unsupported" or not isinstance(expected, list) or expected[0] != "ok":
        raise AssertionError(f"unexpected numeric lexeme behavior: Shen {actual}, Lean {expected}")


def compare_steps(programs):
    frontier = [["configuration", 1, [["process", 0, [], code, [], [], "running"]]] for code in programs]
    states, seen, records, tags = [], set(), [], set()
    while frontier:
        fresh = []
        for state in frontier:
            key = json.dumps(state, separators=(",", ":"))
            if key not in seen:
                seen.add(key)
                fresh.append(state)
        frontier = []
        for start in range(0, len(fresh), 30):
            batch = fresh[start:start + 30]
            observed = oracle_audit.evaluate_shen(batch)
            states.extend(batch)
            records.extend(observed)
            for branches, _ in observed:
                for branch in branches:
                    if branch[0] == "transition":
                        tags.add(branch[1][0])
                        frontier.append(branch[2])
        if len(states) > 300:
            raise AssertionError("unexpected state-space growth")
    wanted = {"self", "send", "handle", "receive", "exit"}
    if not wanted <= tags:
        raise AssertionError(f"missing fragment step constructors: {wanted - tags}")
    source = "import LynxTest.ShenConcurrentOracleEncoding\nopen Lynx.Shen.ConcurrentMachine LynxTest.ShenConcurrentOracleEncoding\ndef main : IO Unit := emit "
    with tempfile.TemporaryDirectory(prefix="lynx-json-steps-") as directory:
        file = Path(directory) / "Audit.lean"
        file.write_text(source + oracle_audit.lean_list([oracle_audit.lean_config(c) for c in states]) + "\n")
        result = subprocess.run([LAKE, "env", "lean", "--run", str(file)], cwd=LEAN,
                                text=True, capture_output=True, timeout=90, check=True)
    reference = json.loads(result.stdout.strip().splitlines()[-1])
    if records != reference:
        index = next(i for i, (a, b) in enumerate(zip(records, reference)) if a != b)
        raise AssertionError(f"step mismatch at {index}: {states[index]}\nShen {records[index]}\nLean {reference[index]}")
    return len(states), sum(len(record[0]) for record in records)


def main():
    subprocess.run([LAKE, "build", "Lynx.Shen.SingleRootJson", "LynxTest.ShenConcurrentOracleEncoding"], cwd=LEAN, check=True)
    cases = corpus()
    requests = [request for _, request in cases]
    programs = []
    for fuel in (0, 1, 4, 5, 8):
        actual, expected = shen_batch(requests, fuel), lean_batch(requests, fuel)
        if len(actual) != len(expected) or len(actual) != len(cases):
            raise AssertionError("number of outputs differs")
        for (name, _), a, e in zip(cases, actual, expected):
            if a != e:
                raise AssertionError(f"{name}, fuel {fuel}: Shen {a} != Lean {e}")
        if fuel == 8:
            programs = [a[1] for a in actual if isinstance(a, list) and a[0] == "ok"]
    numeric_lexeme_boundary()
    states, branches = compare_steps(programs)
    print(f"Matched {len(cases)} decoded requests at five fuel levels; {states} reachable states and {branches} ordered branches match.")
    print("Known conservative difference: Lean accepts 0e0 as a Nat; Shen rejects its float-lexeme transport.")
    print("Finite executable audit only; no executable or JSON-byte refinement and no certificate acceptance.")


if __name__ == "__main__":
    main()
