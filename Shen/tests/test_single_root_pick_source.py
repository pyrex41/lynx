"""Exercise the exact loaded pick body at its two supported positions."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class PickSourceTests(unittest.TestCase):
    def test_supported_indices_and_missing(self):
        expression = ("(do (set *hush* false) (pr (ca.json "
                      "[(crg.pick 0 []) (crg.pick 0 [a]) (crg.pick 1 [a]) "
                      "(crg.pick 1 [a b]) (crg.pick 2 [a b]) (crg.pick -1 [a b])])) )")
        command = [str(HOST), "eval", "-q", "-l", str(ROOT / "Shen/shen/single_root_replay_pick.shen"),
                   "-l", str(ROOT / "Shen/tests/concurrent_oracle_encode.shen"), "-e", expression]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
        output = result.stdout.strip().splitlines()[-1]
        parsed, _ = json.JSONDecoder().raw_decode(output)
        self.assertEqual(parsed, ["missing", ["found", "a"], "missing", ["found", "b"], "missing", "missing"])
