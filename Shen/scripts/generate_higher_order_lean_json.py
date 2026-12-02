#!/usr/bin/env python3
"""Generate a kernel-computable Lean Json value from higher_order.json."""
import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "test/fixtures/translations/higher_order.json"
TARGET = ROOT / "Lean/LynxTest/Fixtures/HigherOrderJson.lean"


def lean(value):
    if isinstance(value, dict):
        return "Json.mkObj [" + ", ".join(
            "(" + json.dumps(key) + ", " + lean(item) + ")"
            for key, item in sorted(value.items())
        ) + "]"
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
    bad_return = copy.deepcopy(value)
    bad_return["files"][0]["contents"][0]["body"]["cases"][1]["body"]["body"]["body"]["values"][0]["tail"]["name"] = 3
    mutations["badMapReturn"] = bad_return
    bad_binder = copy.deepcopy(value)
    bad_binder["files"][0]["contents"][0]["body"]["cases"][1]["body"]["vars"][0]["name"] = 2
    mutations["badMapBinder"] = bad_binder
    bad_fallback = copy.deepcopy(value)
    bad_fallback["files"][0]["contents"][0]["body"]["cases"][2]["body"]["reason"]["value"] = "badarg"
    mutations["badMapFallback"] = bad_fallback
    bad_callback = copy.deepcopy(value)
    bad_callback["files"][0]["contents"][4]["body"]["right"]["computation"]["values"][0]["name"] = "not_the_callback"
    mutations["badRequiresCallback"] = bad_callback
    bad_ensures = copy.deepcopy(value)
    bad_ensures["files"][0]["contents"][5]["body"]["body"]["name"] = "is_integer"
    mutations["badEnsuresTarget"] = bad_ensures
    bad_table = copy.deepcopy(value)
    bad_table["files"][1]["contents"][0]["entries"].append(copy.deepcopy(bad_table["files"][1]["contents"][0]["entries"][0]))
    mutations["badDispatcherTable"] = bad_table
    bad_law = copy.deepcopy(value)
    bad_law["files"][2]["contents"][0]["ensures"]["name"] = "not_the_ensures"
    mutations["badLawEnsures"] = bad_law
    content = (
        "module\n\npublic import Lean.Data.Json\n\n"
        "/-! Generated from test/fixtures/translations/higher_order.json. -/\n\n"
        "namespace LynxTest.HigherOrderJson\nopen Lean\n"
        + "".join("@[expose] public def " + name + " : Json :=\n  " + lean(fixture) + "\n" for name, fixture in mutations.items())
        + "end LynxTest.HigherOrderJson\n"
    )
    if sys.argv[1:] == ["--check"]:
        if not TARGET.is_file() or TARGET.read_text() != content:
            raise SystemExit("Lean higher-order Json value differs from captured JSON")
    elif not sys.argv[1:]:
        TARGET.write_text(content)
    else:
        raise SystemExit("usage: generate_higher_order_lean_json.py [--check]")


if __name__ == "__main__":
    main()
