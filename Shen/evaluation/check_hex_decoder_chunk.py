"""Experimental structural check of OTP's translated hex decoder loops.

The result is deliberately not consumed by the theorem runner.  It checks the
local equation: on eight input characters whose table lookups return nibbles,
and a scalar-compatible accumulator (a multiple of four bits), one block-loop
step appends the same 32 bits as eight scalar-loop steps.
It does not establish that encoded bytes satisfy that premise or prove a law.
"""

import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "Shen/scripts"))
from runner import json_data


class Rejected(Exception):
    pass


def require(condition):
    if not condition:
        raise Rejected()


def node(obj, kind):
    require(isinstance(obj, dict) and obj.get("kind") == kind)
    return obj


def variable(obj):
    return node(obj, "var")["name"]


def integer(obj, value):
    require(node(obj, "integer")["value"] == value)


def atom(obj, value):
    require(node(obj, "atom")["value"] == value)


def clean(obj):
    if isinstance(obj, dict):
        return {k: clean(v) for k, v in obj.items() if k != "span"}
    if isinstance(obj, list):
        return [clean(v) for v in obj]
    return obj


def segment(seg, typ, width, unit, name):
    require(seg.get("type") == typ and seg.get("unit") == unit)
    require(variable(seg["value"]) == name)
    if typ == "integer":
        integer(seg["size"], width)
        require(seg.get("endian") == "big" and seg.get("signed") is False)
    else:
        atom(seg["size"], "all")


def match_head(definition, inputs, acc_in_match):
    params = [variable(p) for p in definition["params"]]
    require(len(params) == 2 and params[0] != params[1])
    body = node(definition["body"], "match")
    exprs = [variable(x) for x in body["expressions"]]
    require(exprs == (params if acc_in_match else params[:1]))
    case = body["cases"][0]
    require(set(case) == {"body", "patterns", "span"})
    patterns = case["patterns"]
    require(len(patterns) == (2 if acc_in_match else 1))
    segments = node(patterns[0], "bitstring_pattern")["segments"]
    require(len(segments) == inputs + 1)
    names = [variable(s["value"]) for s in segments]
    require(len(set(names + params)) == len(names + params))
    for i in range(inputs):
        segment(segments[i], "integer", 8, 1, names[i])
    segment(segments[-1], "binary", None, 1 if acc_in_match else 8, names[-1])
    if acc_in_match:
        require(variable(patterns[1]) not in names + params)
    return params, names, case["body"]


def lookup_bind(body, input_name):
    bind = node(body, "bind")
    require(len(bind["vars"]) == 1)
    result = variable(bind["vars"][0])
    call = node(bind["computation"], "remote_call")
    require(call["module"] == "Erlang.erlang" and call["name"] == "element")
    args = call["args"]
    require(len(args) == 2 and variable(args[0]) == input_name)
    table = node(args[1], "tuple")
    return result, clean(table), bind["body"]


def construct_bind(body, acc, nibbles, acc_unit):
    bind = node(body, "bind")
    require(len(bind["vars"]) == 1)
    result = variable(bind["vars"][0])
    constructor = node(bind["computation"], "bitstring_constructor")
    segments = constructor["segments"]
    require(len(segments) == 1 + len(nibbles))
    segment(segments[0], "binary", None, acc_unit, acc)
    for seg, name in zip(segments[1:], nibbles):
        segment(seg, "integer", 4, 1, name)
    return result, bind["body"]


def recursive_call(body, function, tail, accumulator):
    call = node(body, "local_call")
    require(call["name"] == function)
    require([variable(arg) for arg in call["args"]] == [tail, accumulator])


def check(request):
    modules = [f for f in request["files"] if f["module"] == "Erlang.binary"]
    require(len(modules) == 1)
    definitions = modules[0]["contents"]
    loop_name = "-decode_hex1/1-lbc$^0/2-"
    block_defs = [d for d in definitions if d.get("kind") == "def" and d.get("name") == loop_name]
    scalar_defs = [d for d in definitions if d.get("kind") == "def" and d.get("name") == "decode_hex2"]
    require(len(block_defs) == len(scalar_defs) == 1)
    block, scalar = block_defs[0], scalar_defs[0]
    block_params, inputs, body = match_head(block, 8, True)
    results, tables = [], []
    for name in inputs[:8]:
        result, table, body = lookup_bind(body, name)
        results.append(result)
        tables.append(table)
    require(len(set(results + inputs + block_params)) == len(results + inputs + block_params))
    require(all(table == tables[0] for table in tables))
    built, body = construct_bind(body, block_params[1], results, 1)
    require(built not in results + inputs + block_params)
    recursive_call(body, loop_name, inputs[-1], built)

    scalar_params, scalar_inputs, body = match_head(scalar, 1, False)
    result, table, body = lookup_bind(body, scalar_inputs[0])
    require(table == tables[0])
    require(result not in scalar_params + scalar_inputs)
    built, body = construct_bind(body, scalar_params[1], [result], 4)
    require(built not in scalar_params + scalar_inputs + [result])
    recursive_call(body, "decode_hex2", scalar_inputs[-1], built)
    return True


def self_test(request):
    check(request)
    check_shen(request, "true")
    check_shen(request, "false", reverse_packing=True)
    for mutation in ("shuffle", "missing", "cross-component", "guard"):
        mutated = copy.deepcopy(request)
        module = next(f for f in mutated["files"] if f["module"] == "Erlang.binary")
        function = next(d for d in module["contents"] if d.get("name") == "-decode_hex1/1-lbc$^0/2-")
        case = function["body"]["cases"][0]
        if mutation == "guard":
            case["guard"] = {"kind": "atom", "value": "false"}
        body = case["body"]
        if mutation == "cross-component":
            body["computation"]["args"][0]["name"] = "B"
        while body["computation"]["kind"] != "bitstring_constructor":
            body = body["body"]
        segments = body["computation"]["segments"]
        if mutation == "shuffle":
            segments[1], segments[2] = segments[2], segments[1]
        elif mutation == "missing":
            segments.pop()
        try:
            check(mutated)
        except Rejected:
            check_shen(mutated, "false")
            continue
        raise AssertionError(f"actual decoder AST {mutation} was accepted")
    # Change all copies coherently, so structural independence still passes.
    # These two cases specifically exercise the nibble table check.
    for index in (48, 65):
        mutated = copy.deepcopy(request)
        module = next(f for f in mutated["files"] if f["module"] == "Erlang.binary")
        for name, count in (("-decode_hex1/1-lbc$^0/2-", 8), ("decode_hex2", 1)):
            function = next(d for d in module["contents"] if d.get("name") == name)
            body = function["body"]["cases"][0]["body"]
            for _ in range(count):
                elements = body["computation"]["args"][1]["elements"]
                elements[index - 1]["value"] = 15
                body = body["body"]
        check(mutated)
        check_shen(mutated, "false")
        # False control: without the nibble check, this exact mutation passes.
        check_shen(mutated, "true", bypass_nibbles=True)
    return True


def check_shen(request, expected, bypass_nibbles=False, reverse_packing=False):
    host = os.environ.get("LYNX_SHEN_HOST", str(ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "request.sexp"
        path.write_text(json_data(request), encoding="utf-8")
        expression = (
            f'(let R (lj.decode-json (hd (read-from-string-unprocessed '
            f'(read-file-as-string "{path}")))) '
            '(do (set *hush* false) (pr (hc.check (sr.array (sr.get R "files"))))))'
        )
        command = [host, "eval", "-q"]
        for source in ("Shen/shen/codec.shen", "Shen/shen/runtime.shen",
                       "Shen/shen/numeric.shen", "Shen/shen/terms.shen"):
            command.extend(["-l", str(ROOT / source)])
        chunk = ROOT / "Shen/evaluation/shen/hex_chunk.shen"
        if bypass_nibbles or reverse_packing:
            original = chunk.read_text(encoding="utf-8")
            modified = original
            if bypass_nibbles:
                modified = modified.replace("(hc.hex-table? Table)", "true")
            if reverse_packing:
                modified = modified.replace("(+ (* 16 High) Low)", "(+ (* 16 Low) High)")
            assert modified != original
            chunk = Path(directory) / "no_nibble_check.shen"
            chunk.write_text(modified, encoding="utf-8")
        command.extend(["-l", str(chunk)])
        result = subprocess.run(command + ["-e", expression], text=True, capture_output=True, timeout=60)
        if result.returncode or result.stdout.strip() != expected:
            raise AssertionError(f"Shen chunk check expected {expected}: {result.stdout} {result.stderr}")


if __name__ == "__main__":
    try:
        with open(sys.argv[1]) as source:
            self_test(json.load(source))
    except (Rejected, KeyError, IndexError, TypeError) as exc:
        raise SystemExit(f"decoder chunk rejected: {exc}") from exc
    print("decoder chunk relation checked; shuffled, missing and cross-component nibbles rejected")
