"""Exercise the real translated literal-receive program without a proof verdict."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", os.environ.get(
    "ERLANG_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit")))


class SelfRoundtripProbeTests(unittest.TestCase):
    def request(self):
        request = json.loads((ROOT / "Shen/tests/fixtures/self_roundtrip.json").read_text())
        # Add protocol metadata only; the source definition remains the actual
        # Erlang-to-Core translation captured in the fixture.
        request["files"].extend([
            {"module": "Erlang.program", "contents": [
                {"kind": "fun_table", "name": "fun_table", "entries": []}]},
            {"module": "Erlang.lynx_self_roundtrip.laws", "contents": [
                {"kind": "theorem", "name": "probe", "params": [],
                 "ensures": {"name": "run", "purity": "concurrent"},
                 "table": "Erlang.program.fun_table"}]},
        ])
        return request

    def probe(self, request, host, fuel=32):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "request.json"
            path.write_text(json.dumps(request))
            result = subprocess.run(
                ["python3", str(ROOT / "Shen/scripts/concurrent_probe.py"), str(path),
                 "--module", "Erlang.lynx_self_roundtrip", "--law", "probe",
                 "--host", host, "--fuel", str(fuel)],
                text=True, capture_output=True, check=False, timeout=20)
        return result.returncode, json.loads(result.stdout)

    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
    def test_translated_literal_receive_explores_without_accepting_a_certificate(self):
        code, profile = self.probe(self.request(), str(HOST))
        self.assertEqual(code, 0, profile)
        self.assertEqual(profile, {
            "status": "explored", "accepted": False,
            "terminal_runs": 1, "deadlocks": 0, "cutoffs": 0, "blocked": 0,
            "root_values_shen": "[[atom hello]]",
        })
        _, cutoff = self.probe(self.request(), str(HOST), 0)
        self.assertEqual(cutoff["cutoffs"], 1)
        self.assertFalse(cutoff["accepted"])

    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
    def test_unmatched_literal_receive_deadlocks(self):
        request = self.request()
        receive = request["files"][0]["contents"][0]["body"]["body"]["body"]
        receive["cases"][0]["pattern"]["value"] = "different"
        code, profile = self.probe(request, str(HOST))
        self.assertEqual(code, 0, profile)
        self.assertEqual(profile["terminal_runs"], 0)
        self.assertEqual(profile["deadlocks"], 1)
        self.assertFalse(profile["accepted"])

    def test_literal_pattern_rejects_unexpected_binder_metadata(self):
        request = self.request()
        receive = request["files"][0]["contents"][0]["body"]["body"]["body"]
        receive["cases"][0]["vars"] = [{"kind": "var", "name": 20}]
        code, profile = self.probe(request, "unused-for-unsupported-input")
        self.assertNotEqual(code, 0)
        self.assertEqual(profile, {
            "status": "unsupported", "accepted": False,
            "reason": "literal receive must not bind variables",
        })
