"""Keep the kernel-audited Json AST synchronized with the captured fixture."""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]


class SelfRoundtripJsonFixtureTests(unittest.TestCase):
    def test_lean_json_values_match_captured_fixture_and_mutations(self):
        subprocess.run(["python3", str(ROOT / "Shen/scripts/generate_self_roundtrip_lean_json.py"), "--check"],
                       cwd=ROOT, check=True, timeout=20)
