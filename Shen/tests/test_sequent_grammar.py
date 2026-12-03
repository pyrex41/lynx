"""Focused Shen-YACC smoke test for the inert sequent surface grammar."""

import json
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
        valid = (
            ("[hyp]", "hyp"),
            ("[intro [hyp]]", "[intro hyp]"),
            ("[there [hyp]]", "[there hyp]"),
            ("[both [hyp] [hyp]]", "[both hyp hyp]"),
            ("[intro [both [hyp] [intro [hyp]]]]",
             "[intro [both hyp [intro hyp]]]"),
        )
        for ast, expected in valid:
            with self.subTest(ast=ast):
                result = subprocess.run(
                    command + ["-e", "(do (set *hush* false) (pr (parse-sequent-proof " + ast + ")))"],
                    text=True, capture_output=True, timeout=20)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(result.stdout.strip().splitlines()[-1], expected)

        malformed = (
            "[unknown]",
            "[hyp extra]",
            "[intro]",
            "[intro [hyp] extra]",
            "[both [hyp]]",
            "[both [hyp] [hyp] extra]",
            "(cons intro hyp)",
            "[intro [unknown]]",
            "[[hyp] [unknown]]",
        )
        for ast in malformed:
            with self.subTest(malformed=ast):
                failed = subprocess.run(command + ["-e", "(parse-sequent-proof " + ast + ")"],
                                        text=True, capture_output=True, timeout=20)
                self.assertNotEqual(failed.returncode, 0, failed.stdout + failed.stderr)
                diagnostic = (failed.stdout + failed.stderr).lower()
                self.assertTrue("syntax error" in diagnostic or "parse failure" in diagnostic,
                                diagnostic)

    @unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
    def test_unprocessed_reader_keeps_certificate_source_inert(self):
        source = ROOT / "Shen/evaluation/sequent/grammar.shen"
        command = [str(HOST), "eval", "-q", "-l", str(source)]
        for text, accepted in (
            ("(intro (hyp))", True),
            ("(hyp) (hyp)", False),
            ("(both (hyp)", False),
            ("(set sequent.sentinel true)", False),
            ("'((hyp))", False),
        ):
            with self.subTest(text=text):
                expression = (
                    "(do (set sequent.sentinel false) "
                    f"(let Result (trap-error (do (parse-sequent-source {json.dumps(text)}) accepted) "
                    "                        (/. Error rejected)) "
                    "  (do (set *hush* false) (pr [Result (value sequent.sentinel)]))))"
                )
                result = subprocess.run(command + ["-e", expression],
                                        text=True, capture_output=True, timeout=20)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                verdict = "accepted" if accepted else "rejected"
                self.assertEqual(result.stdout.strip().splitlines()[-1], f"[{verdict} false]")


if __name__ == "__main__":
    unittest.main()
