"""Cross-check every Boolean input of the generated replay decision tree."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


def expected(empty, fuel, step, branch, event):
    if empty:
        return "terminal"
    if not fuel:
        return "fuel"
    if not step:
        return "invalid-step"
    if not branch or not event:
        return "mismatch"
    return "continue-step"


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class ReplayDecisionTests(unittest.TestCase):
    def test_all_decisions_and_predecessor(self):
        inputs = list(itertools.product((False, True), repeat=5))
        forms = []
        for row in inputs:
            arguments = " ".join("true" if x else "false" for x in row)
            forms.append(f"(crg.decision {arguments})")
        forms += [f"(crg.decrement {n})" for n in (-1, 0, 1, 2, 50)]
        forms += ['(crg.atom-goal "ok" "ok")', '(crg.atom-goal "ok" "wrong")']
        expression = "(do (set *hush* false) (pr (ca.json [" + " ".join(forms) + "])))"
        command = [str(HOST), "eval", "-q", "-l", str(ROOT / "Shen/shen/single_root_replay_generated.shen"),
                   "-l", str(ROOT / "Shen/shen/single_root_replay_decision.shen"),
                   "-l", str(ROOT / "Shen/shen/single_root_replay_decrement.shen"),
                   "-l", str(ROOT / "Shen/shen/single_root_replay_atom_goal.shen"),
                   "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
        output = result.stdout.strip().splitlines()[-1]
        parsed, _ = json.JSONDecoder().raw_decode(output)
        self.assertEqual(parsed, [expected(*row) for row in inputs] + [0, 0, 0, 1, 49, True, False])
