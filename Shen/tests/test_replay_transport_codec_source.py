"""Check the codec source shape at the replay transport boundary.

This is a source identity check, not a proof of Shen reader or execution semantics.
"""
from pathlib import Path
import unittest

CODEC = Path(__file__).resolve().parents[1] / "shen/codec.shen"
DECODER = '''(define lj.decode-json
  [jb Bytes] ->
    (if (lj.utf8? Bytes) (lj.bytes-string Bytes)
        (simple-error "invalid UTF-8 byte string in JSON transport"))
  [Head | Tail] -> [(lj.decode-json Head) | (lj.decode-json Tail)]
  [] -> []
  Other -> Other)
'''


def decoder_matches(source):
    marker = "(define lj.decode-json\n"
    return source.count(marker) == 1 and source[source.index(marker):] == DECODER


class CodecSourceTests(unittest.TestCase):
    def test_loaded_decoder_clauses(self):
        self.assertTrue(decoder_matches(CODEC.read_text()))

    def test_mutated_tag_guard_recursion_and_fallback_are_detected(self):
        source = CODEC.read_text()
        for before, after in (("[jb Bytes]", "[jc Bytes]"),
                              ("(lj.utf8? Bytes)", "true"),
                              ("(lj.decode-json Tail)", "Tail"),
                              ("Other -> Other", "Other -> []")):
            with self.subTest(clause=before):
                self.assertEqual(source.count(before), 1)
                self.assertFalse(decoder_matches(source.replace(before, after)))


if __name__ == "__main__":
    unittest.main()
