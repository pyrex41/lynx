#!/usr/bin/env python3
"""Generate a Lean Json value from the captured external protocol fixture."""
import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "Shen/tests/fixtures/self_roundtrip.json"
TARGET = ROOT / "Lean/LynxTest/Fixtures/SelfRoundtripJson.lean"


def lean(value):
    if isinstance(value, dict):
        return "Json.mkObj [" + ", ".join("(" + json.dumps(key) + ", " + lean(item) + ")" for key, item in sorted(value.items())) + "]"
    if isinstance(value, list):
        return "Json.arr #[" + ", ".join(lean(item) for item in value) + "]"
    if isinstance(value, str):
        return "Json.str " + json.dumps(value, ensure_ascii=False)
    if type(value) is int and value >= 0:
        return "toJson (" + str(value) + " : Nat)"
    if value is None:
        return "Json.null"
    if type(value) is bool:
        return "Json.bool " + str(value).lower()
    raise ValueError("unsupported fixture JSON value")


def main():
    value = json.loads(SOURCE.read_text())
    mutations = {"fixture": value}
    bad_binder = copy.deepcopy(value)
    bad_binder["files"][0]["contents"][0]["body"]["body"]["computation"]["args"][0]["name"] = 9
    mutations["badBinder"] = bad_binder
    bad_purity = copy.deepcopy(value)
    bad_purity["files"][0]["contents"][0]["body"]["computation"]["purity"] = "pure"
    mutations["badPurity"] = bad_purity
    bad_guard = copy.deepcopy(value)
    bad_guard["files"][0]["contents"][0]["body"]["body"]["body"]["cases"][0]["guard"]["values"][0]["value"] = "false"
    mutations["badGuard"] = bad_guard
    bad_cases = copy.deepcopy(value)
    cases = bad_cases["files"][0]["contents"][0]["body"]["body"]["body"]["cases"]
    cases.append(copy.deepcopy(cases[0]))
    mutations["badCases"] = bad_cases
    bad_field = copy.deepcopy(value)
    bad_field["files"][0]["contents"][0]["body"]["body"]["computation"]["extra"] = True
    mutations["badField"] = bad_field
    content = "module\n\npublic import Lean.Data.Json\n\n/-! Generated from Shen/tests/fixtures/self_roundtrip.json. -/\n\nnamespace LynxTest.SelfRoundtripJson\nopen Lean\n"
    for name, fixture in mutations.items():
        content += "@[expose] public def " + name + " : Json :=\n  " + lean(fixture) + "\n"
    content += "end LynxTest.SelfRoundtripJson\n"
    if sys.argv[1:] == ["--check"]:
        if TARGET.read_text() != content:
            raise SystemExit("Lean JSON fixture differs from captured JSON")
    elif not sys.argv[1:]:
        TARGET.write_text(content)
    else:
        raise SystemExit("usage: generate_self_roundtrip_lean_json.py [--check]")


if __name__ == "__main__":
    main()
