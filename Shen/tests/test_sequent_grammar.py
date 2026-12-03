"""Focused Shen-YACC smoke test for the inert sequent surface grammar."""

import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


class SequentGrammarTest(unittest.TestCase):
    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
    def test_parse_is_inert_and_rejects_malformed_or_trailing_input(self):
        command = [str(HOST), "eval", "-q",
                   "-l", str(ROOT / "Shen/evaluation/sequent/grammar.shen")]
        valid = ("(do (set *hush* false) (pr (parse-sequent-proof "
                 "[hypothesis h nat evaluate e intro x and-intro case-split x])))")
        result = subprocess.run(command + ["-e", valid], text=True, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip().splitlines()[-1],
                         "[[hypothesis h nat] [evaluate e] [intro x] [and-intro] [case-split x]]")

        for malformed in ("[hypothesis h]", "[intro x unexpected]",
                          "[intro x and-intro garbage]"):
            with self.subTest(malformed=malformed):
                failed = subprocess.run(command + ["-e", "(parse-sequent-proof " + malformed + ")"],
                                        text=True, capture_output=True, timeout=20)
                self.assertNotEqual(failed.returncode, 0, failed.stdout + failed.stderr)
                diagnostic = (failed.stdout + failed.stderr).lower()
                self.assertTrue("syntax error" in diagnostic or "parse failure" in diagnostic,
                                diagnostic)


if __name__ == "__main__":
    unittest.main()
