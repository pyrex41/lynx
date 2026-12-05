"""Regression checks for the exact negative-control release gate."""

import sys
from pathlib import Path
import unittest
import tempfile
import json

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation"))
from check_original_laws import negative_control_status, unavailable_apis, translation_control_verified
from runner import FRONTEND, REPO, sha


class NegativeControlTests(unittest.TestCase):
    key = ("Elixir.FailedProofTest.laws", "false_is_true", 0)
    original = ({"name": "false_is_true"}, {})
    receipt = ("request", "certificate")
    reason = "certificate does not prove the original Lynx theorem: Elixir.FailedProofTest.laws.false_is_true/0"

    def status(self, host, native, *, expected="false_law_rejected", accepted=()):
        return negative_control_status(
            {"expected": expected}, self.key, [self.original], accepted, [], host, native
        )

    def test_false_control_requires_matching_evidence(self):
        row = (*self.original, self.receipt, self.reason, "(normalize)")
        self.assertEqual(self.status([row], [row]), "negative_control_verified")
        self.assertEqual(self.status([row], []), "negative_control_pending")
        for changed in (
            ({"name": "different"}, {}, self.receipt, self.reason, "(normalize)"),
            (*self.original, ("different", "certificate"), self.reason, "(normalize)"),
            (*self.original, self.receipt, "required JSON field is absent", "(normalize)"),
            (*self.original, self.receipt, self.reason, "(unknown)"),
        ):
            with self.subTest(changed=changed):
                self.assertEqual(self.status([row], [changed]), "negative_control_pending")
        self.assertEqual(self.status([row], [row], accepted=[row]), "negative_control_accepted")

    def test_malformed_control_requires_parser_rejection(self):
        malformed = (*self.original, self.receipt, "syntax error here: 40", "(normalize")
        self.assertEqual(
            self.status([malformed], [malformed], expected="invalid_certificate_rejected"),
            "negative_control_verified",
        )
        self.assertEqual(
            self.status([malformed], [malformed], expected="deadlock_rejected"),
            "negative_control_pending",
        )
        self.assertEqual(
            self.status([malformed], [malformed], expected="translation_rejected"),
            "negative_control_pending",
        )

    def test_availability_requires_exact_pin_and_unambiguous_observations(self):
        pin = {"otp": "27.3.4.1", "elixir": "1.18.4"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "availability.txt"
            text = (
                "otp=27.3.4.1\nelixir=1.18.4\n"
                "Integer.ceil_div/2 exported=false call=undefined\n"
                "Integer.popcount/1 exported=false call=undefined\n"
                ":rand.shuffle_s/2 exported=false call=undefined\n"
            )
            path.write_text(text)
            self.assertEqual(len(unavailable_apis(path, pin)), 3)
            with self.assertRaises(ValueError):
                unavailable_apis(path, {**pin, "otp": "29.1.2"})
            path.write_text(text + ":rand.shuffle_s/2 exported=true call=returned\n")
            with self.assertRaises(ValueError):
                unavailable_apis(path, pin)

    def test_translation_control_binds_log_and_frontend(self):
        pin = {"otp": "27.3.4.1", "elixir": "1.18.4"}
        file = "examples/errors/failed_translation.exs"
        law = {
            "module": "Elixir.FailedTranslationTest", "name": "load_nif_succeeds",
            "arity": 0, "file": file, "source_sha256": sha(REPO / file),
        }
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "translation.log"
            log.write_text(
                "** (CompileError) examples/errors/failed_translation.exs:12: unsupported Core expression:\n"
                "primop 'nif_start'\nLynx.Translation.translate/3\n"
                "Result: 0/1 passed\nFailed: 1 laws\n"
            )
            receipt = {
                "pin": pin, "source_sha256": law["source_sha256"],
                "frontend_sha256": {name: sha(REPO / name) for name in [*FRONTEND, "lib/lynx/case.ex"]},
                "exit": 2, "capture_count": 0, "log_sha256": sha(log),
            }
            path = root / "translation-rejection.json"
            path.write_text(json.dumps(receipt))
            self.assertTrue(translation_control_verified(root, law, pin))
            path.write_text(json.dumps({**receipt, "capture_count": 1}))
            self.assertFalse(translation_control_verified(root, law, pin))
            path.write_text(json.dumps(receipt))
            log.write_text("generic compilation failure")
            self.assertFalse(translation_control_verified(root, law, pin))


if __name__ == "__main__":
    unittest.main()
