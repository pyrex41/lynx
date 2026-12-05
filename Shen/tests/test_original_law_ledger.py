"""Regression checks for the exact negative-control release gate."""

import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation"))
from check_original_laws import negative_control_status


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


if __name__ == "__main__":
    unittest.main()
