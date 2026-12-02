#!/usr/bin/env python3
"""Generate a Lean choice list from the portable, audited JSON witness."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "Shen/tests/fixtures/self_roundtrip_replay.json"
TARGET = ROOT / "Lean/LynxTest/Fixtures/SelfRoundtripReplay.lean"


def event(item):
    if item == ["self", 0]:
        return ".self 0"
    if len(item) >= 3 and item[0] in {"send", "handle", "receive", "exit"}:
        kind = item[0]
        expected = 4 if kind in {"send", "handle"} else 3
        if len(item) != expected or item[1] != 0 or (expected == 4 and item[2] != 0):
            raise ValueError("not a root event")
        atom = item[-1]
        if not isinstance(atom, list) or len(atom) != 2 or atom[0] != "atom" or not isinstance(atom[1], str):
            raise ValueError("expected atom payload")
        value = "(.atom " + json.dumps(atom[1], ensure_ascii=False) + ")"
        return "." + kind + (" 0 0 " if expected == 4 else " 0 ") + value
    raise ValueError("unsupported event")


def main():
    certificate = json.loads(SOURCE.read_text())
    if set(certificate) != {"version", "goal", "trace"} or certificate["version"] != "single-root-replay-v1":
        raise ValueError("unsupported certificate")
    goal = certificate["goal"]
    if set(goal) != {"kind", "value"} or goal["kind"] != "atom" or not isinstance(goal["value"], str):
        raise ValueError("unsupported goal")
    choices = []
    for step in certificate["trace"]:
        if set(step) != {"index", "event"} or type(step["index"]) is not int or step["index"] not in (0, 1):
            raise ValueError("unsupported choice")
        choices.append("⟨" + str(step["index"]) + ", " + event(step["event"]) + "⟩")
    content = ("module\n\npublic import Lynx.Shen.SingleRootReplay\n\n"
               "/-! Generated from Shen/tests/fixtures/self_roundtrip_replay.json. -/\n\n"
               "namespace LynxTest.SelfRoundtripReplay\n"
               "open Lynx.Shen.SingleRootReplay\n"
               "@[expose] public def trace : List Choice := [" + ", ".join(choices) + "]\n"
               "end LynxTest.SelfRoundtripReplay\n")
    if sys.argv[1:] == ["--check"]:
        if TARGET.read_text() != content:
            raise SystemExit("Lean replay fixture differs from JSON witness")
    elif not sys.argv[1:]:
        TARGET.write_text(content)
    else:
        raise SystemExit("usage: generate_single_root_replay_lean.py [--check]")


if __name__ == "__main__":
    main()
