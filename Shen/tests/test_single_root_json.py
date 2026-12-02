"""Diagnostic Shen decoder checks; never used for certificate acceptance."""
import audit_single_root_json as audit
import os
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the pinned Shen/JIT executable")
class SingleRootJsonTests(unittest.TestCase):
    def test_lower_and_explore_real_translated_fixture(self):
        cases = dict(audit.corpus())
        result = audit.shen_batch([cases["fixture"]], 5)[0]
        self.assertEqual(result, ["ok", [
            ["self", "$self"],
            ["send", "$send", ["literal", ["pid", 0]], ["literal", ["atom", "hello"]]],
            ["receive", "$receive", ["equals", ["literal", ["atom", "hello"]]]],
            ["return", ["literal", ["atom", "hello"]]],
        ], ["summary", 1, 0, 0, 0, [["atom", "hello"]]]])
        self.assertEqual(audit.shen_batch([cases["fixture"]], 0)[0][2], ["summary", 0, 0, 1, 0, []])
        self.assertEqual(audit.shen_batch([cases["different-pattern-deadlock"]], 5)[0][2],
                         ["summary", 0, 1, 0, 0, []])

    def test_forged_or_unsupported_fields_are_rejected(self):
        cases = dict(audit.corpus())
        keys = ["binder-mismatch", "negative-binder", "self-purity", "send-purity", "send-module",
                "bad-guard", "bad-timeout", "bad-after", "extra-clause", "extra-field", "forged-binder",
                "missing-body", "wrong-module", "extra-definition"]
        self.assertEqual(audit.shen_batch([cases[key] for key in keys], 5), ["unsupported"] * len(keys))


if __name__ == "__main__":
    unittest.main()
