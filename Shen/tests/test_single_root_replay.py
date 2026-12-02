"""Portable witness replay is diagnostic and never accepts a theorem."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
REQUEST = ROOT / "Shen/tests/fixtures/self_roundtrip.json"
CERT = ROOT / "Shen/tests/fixtures/self_roundtrip_replay.json"
SCRIPT = ROOT / "Shen/scripts/single_root_replay.py"


class ReplayFixtureTests(unittest.TestCase):
    def test_lean_choice_list_is_synchronized(self):
        if not (ROOT / "Lean/LynxTest/Fixtures/SelfRoundtripReplay.lean").exists():
            self.skipTest("Lean fixture is absent in the Shen-only export")
        subprocess.run(["python3", str(ROOT / "Shen/scripts/generate_single_root_replay_lean.py"), "--check"],
                       cwd=ROOT, check=True, timeout=20)


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class ReplayTests(unittest.TestCase):
    def run_replay(self, certificate, fuel=5, request=None):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "replay.json"
            path.write_text(json.dumps(certificate))
            source = REQUEST
            if request is not None:
                source = Path(directory) / "request.json"
                source.write_text(json.dumps(request))
            result = subprocess.run(["python3", str(SCRIPT), str(source), str(path), "--host", str(HOST),
                                     "--fuel", str(fuel)], cwd=ROOT, text=True, capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            return json.loads(result.stdout)

    def test_portable_witness_succeeds_diagnostically(self):
        self.assertEqual(self.run_replay(json.loads(CERT.read_text())), {"status": "witness", "accepted": False})

    def test_rejects_wrong_index_event_goal_incomplete_and_fuel(self):
        original = json.loads(CERT.read_text())
        bad_index = copy.deepcopy(original)
        bad_index["trace"][0]["index"] = 1
        bad_event = copy.deepcopy(original)
        bad_event["trace"][1]["event"][-1][-1] = "other"
        bad_goal = copy.deepcopy(original)
        bad_goal["goal"]["value"] = "other"
        incomplete = copy.deepcopy(original)
        incomplete["trace"].pop()
        extra = copy.deepcopy(original)
        extra["trace"].append(copy.deepcopy(extra["trace"][-1]))
        for certificate in (bad_index, bad_event, bad_goal, incomplete, extra):
            result = self.run_replay(certificate)
            self.assertEqual(result["status"], "rejected")
            self.assertIs(result["accepted"], False)
        self.assertEqual(self.run_replay(original, fuel=4),
                         {"status": "rejected", "reason": "fuel", "accepted": False})

    def test_rejects_unsupported_source_and_certificate_fields(self):
        original = json.loads(CERT.read_text())
        request = json.loads(REQUEST.read_text())
        request["files"][0]["contents"][0]["body"]["computation"]["name"] = "spawn"
        self.assertEqual(self.run_replay(original, request=request),
                         {"status": "rejected", "reason": "unsupported-source", "accepted": False})
        original["trace"][0]["extra"] = True
        self.assertEqual(self.run_replay(original), {"status": "rejected", "reason": "invalid-step", "accepted": False})


if __name__ == "__main__":
    unittest.main()
