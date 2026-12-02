"""Generated self/return mutations must disagree with the independent cc oracle."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import audit_single_root_json as audit

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class BasicRootRuleMutationTests(unittest.TestCase):
    def test_mutated_self_and_return_disagree_with_oracle(self):
        loader = importlib.util.spec_from_file_location("replay_ops_generator", ROOT / "Shen/scripts/generate_single_root_replay_ops.py")
        generator = importlib.util.module_from_spec(loader)
        loader.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        states = {
            "self_transform": ["configuration", 1, [["process", 0, [],
                [["self", "me"], ["return", ["literal", ["atom", "hello"]]]],
                [["signal", 0, ["atom", "queued"]]], [["atom", "older"]], "running"]]],
            "return_transform": ["configuration", 1, [["process", 0, [],
                [["return", ["literal", ["atom", "hello"]]]],
                [["signal", 0, ["atom", "queued"]]], [["atom", "older"]], "running"]]],
        }
        mutations = [("self_transform", "environment", {"op": "environment"}),
                     ("self_transform", "process", 1), ("self_transform", "pid", 1),
                     ("return_transform", "queue", {"op": "empty"}),
                     ("return_transform", "mailbox", {"op": "empty"}),
                     ("return_transform", "value", {"op": "atom", "value": "other"}),
                     ("return_transform", "environment", {"op": "bind_result", "name": "$bad", "tail": {"op": "environment"}}),
                     ("return_transform", "process", 1)]
        with tempfile.TemporaryDirectory(prefix="basic-root-mutation-", dir=ROOT / "Shen/tests") as directory:
            generated = Path(directory) / "mutated.shen"
            for group in states:
                for mutation in [None] + [entry for entry in mutations if entry[0] == group]:
                    spec = copy.deepcopy(original)
                    if mutation is not None:
                        spec[mutation[0]][mutation[1]] = mutation[2]
                    source, _ = generator.render(spec)
                    generated.write_text(source)
                    expression = "(do (set *hush* false) (pr (ca.json (let State " + audit.oracle_audit.shen(states[group]) + \
                        " [(ca.record State State) (gra.record State State)]))))"
                    command = [str(HOST), "eval", "-q", "-l", str(ROOT / "Shen/shen/concurrent.shen"),
                               "-l", str(generated), "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
                               "-l", str(ROOT / "Shen/tests/generated_root_audit.shen"), "-e", expression]
                    completed = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
                    observed, _ = json.JSONDecoder().raw_decode(completed.stdout.strip().splitlines()[-1])
                    if mutation is None:
                        self.assertEqual(observed[0], observed[1], group)
                    else:
                        self.assertNotEqual(observed[0], observed[1], mutation[:2])
