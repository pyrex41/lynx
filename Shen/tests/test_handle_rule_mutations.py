"""Generated queue-handle mutations must differ from the independent cc oracle."""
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
class HandleRuleMutationTests(unittest.TestCase):
    def test_generated_handle_mutations_disagree_with_oracle(self):
        loader = importlib.util.spec_from_file_location("replay_ops_generator", ROOT / "Shen/scripts/generate_single_root_replay_ops.py")
        generator = importlib.util.module_from_spec(loader)
        loader.loader.exec_module(generator)
        original = json.loads((ROOT / "Shen/spec/single_root_replay_ops.json").read_text())
        state = ["configuration", 1, [["process", 0, [],
            [["receive", "selected", ["equals", ["literal", ["atom", "other"]]]],
             ["return", ["literal", ["atom", "hello"]]]],
            [["signal", 0, ["atom", "first"]], ["signal", 0, ["atom", "second"]]],
            [["atom", "older"]], "running"]]]
        expression = "(do (set *hush* false) (pr (ca.json (let State " + audit.oracle_audit.shen(state) + \
            " [(ca.record State State) (gra.record State State)]))))"
        cases = [None, ("queue", {"op": "original"}), ("mailbox", {"op": "mailbox"}),
                 ("receiver", 1), ("source", 1)]
        with tempfile.TemporaryDirectory(prefix="handle-mutation-", dir=ROOT / "Shen/tests") as directory:
            generated = Path(directory) / "mutated.shen"
            for mutation in cases:
                spec = copy.deepcopy(original)
                if mutation is not None:
                    spec["handle_transform"][mutation[0]] = mutation[1]
                source, _ = generator.render(spec)
                generated.write_text(source)
                command = [str(HOST), "eval", "-q", "-l", str(ROOT / "Shen/shen/concurrent.shen"),
                           "-l", str(generated), "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"),
                           "-l", str(ROOT / "Shen/tests/generated_root_audit.shen"), "-e", expression]
                completed = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
                observed, _ = json.JSONDecoder().raw_decode(completed.stdout.strip().splitlines()[-1])
                if mutation is None:
                    self.assertEqual(observed[0], observed[1])
                else:
                    self.assertNotEqual(observed[0], observed[1], mutation[0])
