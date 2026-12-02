#!/usr/bin/env python3
"""Fresh kernel checks of actual loaded sources and specific mutations.

Lake does not track include_str inputs, so invoke Lean directly each time.
"""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "Lean"
MODULE = ROOT / "Lean/Lynx/Shen/GeneratedShenSource.lean"
RECEIVE_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedReceiveSource.lean"
DISPATCH_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedDispatch.lean"
DRIVER_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedDriverSource.lean"
PICK_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedPickSource.lean"
DECISION_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedDecisionSource.lean"
PRIMITIVE_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedPrimitiveSource.lean"
STEP_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedStepSource.lean"
FIELD_MODULE = ROOT / "Lean/Lynx/Shen/GeneratedFieldSource.lean"
RULES = {
    "self": "single_root_replay_self.shen",
    "return": "single_root_replay_return.shen",
    "send": "single_root_replay_send.shen",
    "handle": "single_root_replay_handle.shen",
    "select": "single_root_replay_select.shen",
    "keep": "single_root_replay_keep.shen",
    "received": "single_root_replay_received.shen",
    "receive": "single_root_replay_receive.shen",
    "dispatch": "single_root_replay_steps.shen",
    "pick": "single_root_replay_pick.shen",
    "decision": "single_root_replay_decision.shen",
    "decrement": "single_root_replay_decrement.shen",
    "atomGoal": "single_root_replay_atom_goal.shen",
    "event": "step_decoder_event.shen",
    "index": "step_decoder_index.shen",
    "step": "step_decoder_step.shen",
    "stepValues": "step_decoder_step-values.shen",
    "entries": "field_helper_entries.shen",
    "getList": "field_helper_get-list.shen",
    "get": "field_helper_get.shen",
    "keysOk": "field_helper_keys-ok.shen",
    "fields": "field_helper_fields.shen",
}
DRIVER_NAMES = ("replay", "startRoute", "stepFound", "next", "stepRoute",
                "transitionFound", "eventMatches", "selected", "selectionRoute", "finished")
RULES.update({name: f"replay_driver_{i}.shen" for i, name in enumerate(DRIVER_NAMES)})
MUTATIONS = (
    ("self", "[self 0]", "[send 0]"),
    ("return", "[exit 0", "[self 0"),
    ("send", "[pid 0]", "[pid 1]"),
    ("send", "[process 0", "[process 1"),
    ("send", "(append Queue", "(append []"),
    ("handle", "[signal 0", "[signal 1"),
    ("handle", "(append Mailbox", "(append []"),
    ("handle", "_ -> []", "_ -> [bad]"),
    ("select", "(= Message Pattern)", "(= Message More)"),
    ("keep", "[Skipped | More]", "More"),
    ("received", "[[Name Message] | Env]", "Env"),
    ("received", "_ _ _ _ _ _ -> []", "_ _ _ _ _ _ -> [bad]"),
    ("receive", "[atom Pattern]", "[pid 0]"),
    ("dispatch", "(crg.root-self State)", "(crg.root-send State)"),
    ("pick", "0 [Item | _]", "1 [Item | _]"),
    ("pick", "_ _ -> missing", "_ _ -> [found bad]"),
    ("decision", "if Empty terminal", "if Empty fuel"),
    ("decision", "if EventMatches continue-step mismatch", "if EventMatches mismatch continue-step"),
    ("decrement", "(> N 0)", "(> N 1)"),
    ("decrement", "(- N 1)", "(- N 2)"),
    ("atomGoal", "(= Actual Expected)", "(= Actual Actual)"),
    ("event", '"self"', '"spawn"'),
    ("index", '"0"', '"2"'),
    ("step", '"index"', '"extra"'),
    ("stepValues", "found Index Event", "found Event Index"),
    ("entries", "[jo Entries] -> Entries", "[jo Entries] -> invalid"),
    ("getList", "Key [[Key Value]", "Key [[Other Value]"),
    ("get", "(sd.entries Object)", "Object"),
    ("keysOk", "(not (element? Key Seen))", "(element? Key Seen)"),
    ("fields", "Entries Allowed []", "Entries Allowed [bad]"),
    ("replay", "(> Fuel 0)", "(> Fuel 1)"),
    ("startRoute", "[rejected fuel]", "[witness]"),
    ("stepRoute", "(crg.pick Index Steps)", "(crg.pick 0 Steps)"),
    ("eventMatches", "]] Event -> true", "]] Other -> true"),
    ("selectionRoute", "(crg.decrement Fuel)", "Fuel"),
    ("finished", "[rejected not-terminal-or-goal]", "[witness]"),
)


def check(path: Path) -> None:
    subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN, check=True)


def main() -> None:
    # Check the *actual* source inputs, independently of cached Lake outputs.
    check(MODULE)
    check(RECEIVE_MODULE)
    check(DISPATCH_MODULE)
    check(DRIVER_MODULE)
    check(PICK_MODULE)
    check(DECISION_MODULE)
    check(PRIMITIVE_MODULE)
    check(STEP_MODULE)
    check(FIELD_MODULE)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        lines = ["module", "import Lynx.Shen.GeneratedDispatch", "import Lynx.Shen.GeneratedDriverSource", "import Lynx.Shen.GeneratedPickSource", "import Lynx.Shen.GeneratedDecisionSource", "import Lynx.Shen.GeneratedPrimitiveSource", "import Lynx.Shen.GeneratedStepSource", "import Lynx.Shen.GeneratedFieldSource",
                 "open Lynx.Shen.GeneratedShenSyntax", "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 0"]
        for index, (name, before, after) in enumerate(MUTATIONS):
            original = (ROOT / "Shen/shen" / RULES[name]).read_text()
            if before not in original:
                raise ValueError(f"mutation anchor missing: {name}: {before}")
            mutated = root / f"rule-{index}.shen"
            mutated.write_text(original.replace(before, after, 1))
            # Prove each changed source is rejected, rather than treating an
            # arbitrary Lean failure as evidence of a failed source check.
            if name in {"event", "index", "step", "stepValues"}:
                comparison = "stepSourceMatches"
                definition = name + "Procedure"
            else:
                comparison = ("procedureSourceMatches" if name in {"select", "keep", "received", "receive", "dispatch", "pick", "decision", "decrement", "atomGoal", "entries", "getList", "get", "keysOk", "fields", *DRIVER_NAMES}
                              else "sourceMatches")
                definition = name + ("Procedure" if comparison == "procedureSourceMatches" else "Rule")
            lines += [f"example : {comparison} (include_str {json.dumps(str(mutated))}) {definition} = false := by",
                      "  decide +kernel"]
        batch = root / "Mutations.lean"
        batch.write_text("\n".join(lines) + "\n")
        check(batch)
    print(f"kernel checked actual sources and rejected {len(MUTATIONS)} mutations")


if __name__ == "__main__":
    main()
