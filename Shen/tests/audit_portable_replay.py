#!/usr/bin/env python3
"""Finite cross-executable check of the source-shaped portable replay model."""
import copy
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HOST = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
LAKE = os.environ.get("LYNX_LAKE", "lake")
REQUEST = ROOT / "Shen/tests/fixtures/self_roundtrip.json"
CERT = ROOT / "Shen/tests/fixtures/self_roundtrip_replay.json"
spec = importlib.util.spec_from_file_location("lynx_runner", ROOT / "Shen/scripts/runner.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def corpus():
    original = json.loads(CERT.read_text())
    cases = []
    for indices in itertools.product((0, 1), repeat=len(original["trace"])):
        cert = copy.deepcopy(original)
        for step, index in zip(cert["trace"], indices):
            step["index"] = index
        cases.append(cert)
    for size in range(len(original["trace"])):
        cert = copy.deepcopy(original)
        cert["trace"] = cert["trace"][:size]
        cases.append(cert)
    for index in range(len(original["trace"])):
        cert = copy.deepcopy(original)
        cert["trace"][index]["event"] = ["exit", 0, ["atom", "wrong"]]
        cases.append(cert)
    for goal in ("wrong", "true"):
        cert = copy.deepcopy(original)
        cert["goal"]["value"] = goal
        cases.append(cert)
    cert = copy.deepcopy(original)
    cert["trace"].append(copy.deepcopy(cert["trace"][-1]))
    cases.append(cert)
    return cases


def encoded(value):
    return runner.json_data(value).replace("(", "[").replace(")", "]")


def shen_batch(request, certificates, fuel):
    data = encoded(certificates)
    expression = ("(do (set *hush* false) (pr (ca.json (pra.batch "
                  f'(hd (tl (lj.decode-json {data}))) '
                  f'(sd.decode (lj.decode-json {encoded(request)}) "Erlang.lynx_self_roundtrip" "run") '
                  f'{fuel}))))')
    command = [HOST, "eval", "-q", "-l", str(ROOT / "Shen/shen/codec.shen"),
               "-l", str(ROOT / "Shen/shen/concurrent.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_probe.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_generated.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_self.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_send.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_handle.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_select.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_keep.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_received.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_receive.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_return.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay_steps.shen"),
               "-l", str(ROOT / "Shen/shen/single_root_replay.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_0.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_1.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_2.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_3.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_4.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_5.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_6.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_7.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_8.shen"),
               "-l", str(ROOT / "Shen/shen/replay_driver_9.shen"),
               "-l", str(ROOT / "Shen/tests/portable_replay_audit.shen"),
               "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
    output = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=60, check=True).stdout.strip().splitlines()[-1]
    result, end = json.JSONDecoder().raw_decode(output)
    while output[end:].strip():
        duplicate, consumed = json.JSONDecoder().raw_decode(output[end:].lstrip())
        if duplicate != result:
            raise AssertionError("unexpected extra Shen output")
        end = len(output) - len(output[end:].lstrip()) + consumed
    return result


def main():
    subprocess.run([LAKE, "build", "Lynx.Shen.SingleRootPortableReplay", "Lynx.Shen.SingleRootJson"], cwd=ROOT / "Lean", check=True)
    request = json.loads(REQUEST.read_text())
    cases = corpus()
    positives = 0
    with tempfile.TemporaryDirectory(prefix="lynx-replay-audit-") as directory:
        path = Path(directory) / "certs.json"
        path.write_text(json.dumps(cases))
        for fuel in (0, 1, 4, 5, 6):
            actual = []
            for start in range(0, len(cases), 10):
                actual.extend(shen_batch(request, cases[start:start + 10], fuel))
            result = subprocess.run([LAKE, "env", "lean", "--run", str(ROOT / "Shen/tests/portable_replay_oracle.lean"),
                                     str(REQUEST), str(path), str(fuel)], cwd=ROOT / "Lean", text=True,
                                    capture_output=True, timeout=90, check=True)
            expected = json.loads(result.stdout.strip().splitlines()[-1])
            if len(actual) != len(expected) or len(actual) != len(cases):
                raise AssertionError("number of replay results differs")
            for index, (a, b) in enumerate(zip(actual, expected)):
                if a != b:
                    raise AssertionError(f"certificate {index}, fuel {fuel}: Shen {a}, Lean {b}")
            positives += sum(actual)
    if positives != 2:
        raise AssertionError(f"expected the original witness at fuel 5 and 6, got {positives}")
    print(f"Matched {len(cases)} portable traces at five fuel levels; {positives} positive witnesses.")
    print("Finite executable audit only; not a proof of Shen or JSON-byte refinement.")


if __name__ == "__main__":
    main()
