"""Keep the kernel-audited higher-order Json AST synchronized with its fixture."""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]


class HigherOrderJsonFixtureTests(unittest.TestCase):
    @unittest.skipUnless((ROOT / "Lean/lakefile.toml").is_file(),
                         "Lean fixture sources are absent from this checkout")
    def test_lean_json_value_matches_captured_fixture(self):
        subprocess.run(
            ["python3", str(ROOT / "Shen/scripts/generate_higher_order_lean_json.py"), "--check"],
            cwd=ROOT, check=True, timeout=20,
        )
