#!/usr/bin/env python3
"""Compare every reachable subset-machine step with the Shen executable.

This finite executable audit is not a proof that either implementation refines
Lynx.Concurrent or that their inputs cover all translated Core programs.
"""
import json
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "Lean"
HOST = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
LAKE = os.environ.get("LYNX_LAKE", "lake")

TAGS = {"configuration", "process", "signal", "atom", "pid", "literal", "variable",
        "self", "spawn", "builtin", "send", "receive", "return", "equals", "any", "done", "integer"}


def shen(value):
    if isinstance(value, list):
        if value and value[0] == "process":
            values = [shen(x) for x in value]
            values[0] = "process"
            if value[6] == "running":
                values[6] = "running"
            return "[" + " ".join(values) + "]"
        values = [shen(x) for x in value]
        if value and isinstance(value[0], str) and value[0] in TAGS:
            values[0] = value[0]
        return "[" + " ".join(values) + "]"
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=True)
    if type(value) is int:
        return str(value)
    raise ValueError(f"unsupported Shen value {value!r}")


def lean_string(value):
    return json.dumps(value, ensure_ascii=True)


def lean_value(value):
    tag, arg = value
    rendered = lean_string(arg) if tag == "atom" else (f"({arg} : Int)" if tag == "integer" else str(arg))
    return f"(.{tag} {rendered})"


def lean_expr(value):
    tag, arg = value
    return f"(.{tag} {lean_value(arg) if tag == 'literal' else lean_string(arg)})"


def lean_pattern(value):
    if value == ["any"]:
        return ".any"
    if value[0] == "equals":
        return f"(.equals {lean_expr(value[1])})"
    raise ValueError(f"unsupported pattern {value!r}")


def lean_instruction(value):
    tag = value[0]
    if tag == "self":
        return f"(.self {lean_string(value[1])})"
    if tag == "spawn":
        return f"(.spawn {lean_string(value[1])} {lean_list([lean_instruction(item) for item in value[2]])})"
    if tag == "builtin":
        return f"(.builtin {lean_string(value[1])} {lean_string(value[2])} {lean_list([lean_expr(arg) for arg in value[3]])})"
    if tag == "send":
        return f"(.send {lean_string(value[1])} {lean_expr(value[2])} {lean_expr(value[3])})"
    if tag == "receive":
        return f"(.receive {lean_string(value[1])} {lean_pattern(value[2])})"
    if tag == "return":
        return f"(.returnValue {lean_expr(value[1])})"
    raise ValueError(f"unsupported instruction {value!r}")


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def lean_process(value):
    _, pid, env, code, queue, mailbox, status = value
    bindings = lean_list([f"({lean_string(name)}, {lean_value(val)})" for name, val in env])
    instructions = lean_list([lean_instruction(item) for item in code])
    signals = lean_list([f"({source}, {lean_value(message)})" for _, source, message in queue])
    messages = lean_list([lean_value(item) for item in mailbox])
    status_expr = ".running" if status == "running" else f"(.done {lean_value(status[1])})"
    return f"⟨{pid}, {bindings}, {instructions}, {signals}, {messages}, {status_expr}⟩"


def lean_config(value):
    _, next_pid, processes = value
    return f"⟨{next_pid}, {lean_list([lean_process(p) for p in processes])}⟩"


def evaluate_shen(configs):
    expression = "(do (set *hush* false) (pr (ca.json (ca.records " + shen(configs) + "))))"
    result = subprocess.run([HOST, "eval", "-q", "-l", str(ROOT / "Shen/shen/concurrent.shen"),
                             "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression],
                            cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
    output = result.stdout.strip().splitlines()[-1]
    parsed, end = json.JSONDecoder().raw_decode(output)
    # Some Shen/JIT hosts echo the final value after `pr` as well.
    while output[end:].strip():
        duplicate, consumed = json.JSONDecoder().raw_decode(output[end:].lstrip())
        if duplicate != parsed:
            raise ValueError("unexpected extra Shen output")
        end = len(output) - len(output[end:].lstrip()) + consumed
    return parsed


def corpus():
    lit = lambda x: ["literal", x]
    var = lambda x: ["variable", x]
    atom = lambda x: ["atom", x]
    pid = lambda x: ["pid", x]
    process = lambda ident, env, code: ["process", ident, env, code, [], [], "running"]
    self_send = ["configuration", 1, [process(0, [], [
        ["self", "me"], ["send", "sent", var("me"), lit(atom("one"))],
        ["receive", "msg", ["any"]], ["return", var("msg")]])]]
    selective = ["configuration", 1, [process(0, [], [
        ["self", "me"], ["send", "a", var("me"), lit(atom("a"))],
        ["send", "b", var("me"), lit(atom("b"))], ["receive", "first", ["equals", lit(atom("b"))]],
        ["receive", "second", ["any"]], ["return", var("second")]])]]
    race = ["configuration", 3, [
        process(0, [], [["receive", "first", ["any"]], ["receive", "second", ["any"]], ["return", var("first")]]),
        process(1, [], [["send", "result", lit(pid(0)), lit(atom("a"))], ["return", var("result")]]),
        process(2, [], [["send", "result", lit(pid(0)), lit(atom("b"))], ["return", var("result")]])]]
    dead = ["configuration", 1, [process(0, [], [
        ["send", "sent", lit(pid(7)), lit(atom("lost"))], ["return", var("sent")]])]]
    unsupported = ["configuration", 1, [process(0, [], [["send", "sent", var("missing"), lit(atom("a"))]])]]
    nonpid = ["configuration", 1, [process(0, [], [["send", "sent", lit(atom("bad")), lit(atom("a"))]])]]
    deadlock = ["configuration", 1, [process(0, [], [["receive", "x", ["any"]], ["return", var("x")]])]]
    stopped = ["process", 1, [], [], [["signal", 0, atom("old")]], [], ["done", atom("ok")]]
    send_dead = ["configuration", 2, [process(0, [], [
        ["send", "sent", lit(pid(1)), lit(atom("lost"))], ["return", var("sent")]]), stopped]]
    uncertain = ["configuration", 1, [["process", 0, [],
        [["receive", "x", ["equals", var("missing")]], ["return", var("x")]],
        [["signal", 0, atom("queued")]], [], "running"]]]
    premature_return = ["configuration", 1, [process(0, [], [
        ["return", lit(atom("done"))], ["self", "later"]])]]
    simultaneous = ["configuration", 1, [["process", 0, [],
        [["receive", "x", ["any"]], ["return", var("x")]],
        [["signal", 0, atom("later")]], [atom("ready")], "running"]]]
    capture = ["configuration", 1, [process(0, [["child", atom("original")], ["root", pid(0)]], [
        ["spawn", "child", [["send", "sent", var("root"), var("child")], ["return", var("sent")]]],
        ["receive", "message", ["any"]], ["return", var("message")]])]]
    intlit = lambda n: lit(["integer", n])
    arithmetic = ["configuration", 1, [process(0, [], [
        ["builtin", "sum", "add", [intlit(-2), intlit(3)]],
        ["builtin", "same", "equal", [var("sum"), intlit(1)]], ["return", var("same")]])]]
    too_large = ["configuration", 1, [process(0, [], [
        ["builtin", "sum", "add", [intlit(1000000001), intlit(0)]], ["return", var("sum")]])]]
    invalid_args = ["configuration", 1, [process(0, [], [
        ["builtin", "sum", "add", [lit(atom("x")), intlit(1)]], ["return", var("sum")]])]]
    unknown_arg = ["configuration", 1, [process(0, [], [
        ["builtin", "sum", "add", [var("missing"), intlit(1)]], ["return", var("sum")]])]]
    large_equal = ["configuration", 1, [process(0, [], [
        ["builtin", "same", "equal", [intlit(1000000001), intlit(1000000001)]], ["return", var("same")]])]]
    wrong_arity = ["configuration", 1, [process(0, [], [
        ["builtin", "sum", "add", [intlit(1)]], ["return", var("sum")]])]]
    unknown_operator = ["configuration", 1, [process(0, [], [
        ["builtin", "value", "unknown", []], ["return", var("value")]])]]
    probe_path = ROOT / "Shen/scripts/concurrent_probe.py"
    spec = importlib.util.spec_from_file_location("concurrent_probe", probe_path)
    probe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(probe)
    workers_request = json.loads((ROOT / "Shen/tests/fixtures/workers_original_request.json").read_text())
    workers = probe.compile_law(workers_request, "Elixir.WorkersProofsTest", "sum_workers_is_three")
    workers_initial = ["configuration", 1, [process(0, [], workers)]]
    roundtrip_request = json.loads((ROOT / "Shen/tests/fixtures/self_roundtrip.json").read_text())
    compiler = probe.Compiler(roundtrip_request["files"], "Erlang.program.fun_table")
    roundtrip = compiler.call_source(
        "Erlang.lynx_self_roundtrip", "run", [],
        lambda value: [probe.form("return", compiler.term(value))], 256,
    )
    roundtrip_initial = ["configuration", 1, [process(0, [], roundtrip)]]
    return [self_send, selective, race, dead, unsupported, nonpid, deadlock,
            send_dead, uncertain, premature_return, simultaneous, capture, arithmetic, too_large,
            invalid_args, unknown_arg, large_equal, wrong_arity, unknown_operator, workers_initial, roundtrip_initial]


def main():
    subprocess.run([LAKE, "build", "LynxTest.ShenConcurrentOracleEncoding"], cwd=LEAN, check=True)
    frontier = corpus()
    states, seen, records = [], set(), []
    while frontier:
        fresh = []
        for config in frontier:
            key = json.dumps(config, separators=(",", ":"))
            if key not in seen:
                seen.add(key)
                fresh.append(config)
        frontier = []
        for start in range(0, len(fresh), 30):
            batch = fresh[start:start + 30]
            observed = evaluate_shen(batch)
            if len(observed) != len(batch):
                raise AssertionError("Shen did not return one record per input")
            states.extend(batch)
            records.extend(observed)
            for branches, _ in observed:
                frontier.extend(branch[2] for branch in branches if branch[0] == "transition")
        if len(states) > 5000:
            raise RuntimeError("audit corpus exceeded its explicit state limit")
    source = "import LynxTest.ShenConcurrentOracleEncoding\nopen Lynx.Shen.ConcurrentMachine LynxTest.ShenConcurrentOracleEncoding\ndef main : IO Unit := emit "
    with tempfile.TemporaryDirectory(prefix="lynx-concurrent-oracle-") as directory:
        path = Path(directory) / "Audit.lean"
        path.write_text(source + lean_list([lean_config(config) for config in states]) + "\n")
        result = subprocess.run([LAKE, "env", "lean", "--run", str(path)], cwd=LEAN,
                                text=True, capture_output=True, timeout=120, check=True)
    expected = json.loads(result.stdout.strip().splitlines()[-1])
    if len(expected) != len(records):
        raise AssertionError("Lean did not return one record per input")
    for index, (actual, reference) in enumerate(zip(records, expected)):
        if actual != reference:
            raise AssertionError(f"state {index}: {json.dumps(states[index])}\nShen: {actual}\nLean: {reference}")
    print(f"Compared {len(states)} reachable configurations and {sum(len(r[0]) for r in records)} ordered branches; exact match.")
    print("Executable audit only: the corpus and JSON encoders are not a proof of Shen/Core/OTP refinement.")


if __name__ == "__main__":
    main()
