"""The diagnostic probe consumes the original workers example's Core data."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
SCRIPT = ROOT / "Shen/scripts/concurrent_probe.py"
FIXTURE = ROOT / "Shen/tests/fixtures/workers_original_request.json"


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class ConcurrentProbeTests(unittest.TestCase):
    def probe(self, program, fuel=32):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "request.json"
            path.write_text(json.dumps(program))
            result = subprocess.run(["python3", str(SCRIPT), str(path), "--module", "Elixir.WorkersProofsTest",
                                     "--law", "sum_workers_is_three", "--host", str(HOST), "--fuel", str(fuel)],
                                    cwd=ROOT, text=True, capture_output=True, timeout=35)
            return result.returncode, json.loads(result.stdout)

    def test_original_workers_and_mutated_worker_are_explored_but_never_accepted(self):
        program = json.loads(FIXTURE.read_text())
        status, result = self.probe(program)
        self.assertEqual(status, 0, result)
        self.assertEqual(result["accepted"], False)
        self.assertGreater(result["terminal_runs"], 0)
        self.assertEqual((result["deadlocks"], result["cutoffs"], result["blocked"]), (0, 0, 0))
        self.assertEqual(result["root_values_shen"], "[[atom true]]")
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["args"][1]["value"] = 4
        status, result = self.probe(changed)
        self.assertEqual(status, 0, result)
        self.assertEqual(result["root_values_shen"], "[[atom false]]")
        self.assertFalse(result["accepted"])

    def test_cutoff_and_unsupported_effect_never_become_verdicts(self):
        program = json.loads(FIXTURE.read_text())
        status, result = self.probe(program, fuel=2)
        self.assertEqual(status, 0, result)
        self.assertGreater(result["cutoffs"], 0)
        self.assertEqual(result["terminal_runs"], 0)
        self.assertFalse(result["accepted"])
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["name"] = "link"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        self.assertFalse(result["accepted"])

    def test_rejects_wrong_dispatch_table_and_call_purity(self):
        program = json.loads(FIXTURE.read_text())
        changed = copy.deepcopy(program)
        theorem = next(item for file in changed["files"] for item in file["contents"]
                       if item.get("kind") == "theorem")
        theorem["table"] = "Erlang.program.unrelated"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        changed = copy.deepcopy(program)
        definition = next(item for file in changed["files"] for item in file["contents"]
                          if item.get("name") == "-sum_workers/0-fun-1-" and item.get("kind") == "def")
        definition["body"]["purity"] = "pure"
        status, result = self.probe(changed)
        self.assertNotEqual(status, 0)
        self.assertEqual(result["status"], "unsupported")
        self.assertFalse(result["accepted"])
