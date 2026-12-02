"""The diagnostic probe must not accept the translated literal-receive fixture."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class SelfRoundtripProbeTests(unittest.TestCase):
    def test_literal_receive_remains_unsupported_and_unaccepted(self):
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
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "request.json"
            path.write_text(json.dumps(request))
            result = subprocess.run(
                ["python3", str(ROOT / "Shen/scripts/concurrent_probe.py"), str(path),
                 "--module", "Erlang.lynx_self_roundtrip", "--law", "probe",
                 "--host", "unused-for-unsupported-input"],
                text=True, capture_output=True, check=False, timeout=20)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(json.loads(result.stdout), {
            "status": "unsupported", "accepted": False,
            "reason": "receive pattern or guard is unsupported"})
