"""Focused tests for tuple, map, list, and pattern helpers in terms.shen."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
SHEN = ROOT / "Shen"
HOST = Path(os.environ.get("LYNX_SHEN_HOST", os.environ.get(
    "ERLANG_SHEN_HOST", str(SHEN / ".tools/shen-jit/build/shen-jit"))))


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class TermHelpersTests(unittest.TestCase):
    def eval(self, expression: str) -> str:
        result = subprocess.run(
            [str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"),
             "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/terms.shen"),
             "-e", f"(do (set *hush* false) (pr {expression}))"],
            capture_output=True, text=True, cwd=ROOT, timeout=20,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_tuple_size_element_and_bounds(self):
        out = self.eval('[(st.builtin "Erlang.erlang" "tuple_size" '
                        '[[ev-tuple [[ev-atom "a"] [ev-int "2"]]]] []) '
                        '(st.builtin "Erlang.erlang" "element" '
                        '[[ev-int "2"] [ev-tuple [[ev-atom "a"] [ev-int "2"]]]] []) '
                        '(st.builtin "Erlang.erlang" "element" '
                        '[[ev-int "999999999999999999999999999999"] [ev-tuple [[ev-atom "a"]]]] [])]')
        self.assertIn('ev-int', out)
        self.assertIn('ev-atom', out)
        self.assertIn('badarg', out)

    def test_decimal_counter_and_setelement_indices_above_nine(self):
        values = " ".join(f'[ev-int "{i}"]' for i in range(1, 13))
        out = self.eval(f'[(st.decimal-increment "9") '
                        f'(st.builtin "Erlang.erlang" "tuple_size" [[ev-tuple [{values}]]] []) '
                        f'(st.builtin "Erlang.erlang" "element" [[ev-int "10"] [ev-tuple [{values}]]] []) '
                        f'(st.builtin "Erlang.erlang" "element" [[ev-int "11"] [ev-tuple [{values}]]] []) '
                        f'(st.builtin "Erlang.erlang" "element" [[ev-int "12"] [ev-tuple [{values}]]] []) '
                        f'(st.builtin "Erlang.erlang" "setelement" '
                        f'[[ev-int "12"] [ev-tuple [{values}]] [ev-atom "changed"]] [])]')
        self.assertIn('10', out)
        self.assertIn('11', out)
        self.assertIn('12', out)
        self.assertIn('changed', out)

    def test_unknown_builtin_inputs_block_and_unknown_pair_head_blocks(self):
        out = self.eval('[(st.builtin "Erlang.erlang" "element" '
                        '[[ev-var "index"] [ev-tuple [[ev-atom "x"]]]] []) '
                        '(st.builtin "Erlang.maps" "get" '
                        '[[ev-atom "key"] [ev-var "map"]] []) '
                        '(st.builtin "Erlang.maps" "from_list" '
                        '[[ev-cons [ev-var "pair"] [ev-nil]]] [])]')
        self.assertEqual(out.count('blocked'), 3)

    def test_exact_map_lookup_and_duplicate_first_binding(self):
        out = self.eval('[(st.map-get [ev-int "1"] '
                        '[[[ev-int "1"] [ev-atom "first"]] [[ev-int "1"] [ev-atom "later"]]] []) '
                        '(st.map-find [ev-int "1"] '
                        '[[[ev-int "1"] [ev-atom "first"]] [[ev-int "1"] [ev-atom "later"]]] []) '
                        '(st.visible [[[ev-int "1"] [ev-atom "first"]] '
                        '[[ev-int "1"] [ev-atom "later"]]])]')
        self.assertIn('first', out)
        self.assertNotIn('later', out)

    def test_unknown_symbolic_key_comparison_blocks_lookup(self):
        out = self.eval('(st.map-find [ev-var "key"] '
                        '[[[ev-int "1"] [ev-atom "value"]]] [])')
        self.assertIn('unknown', out)

    def test_unicode_atom_key_and_exact_atom_integer_distinction(self):
        out = self.eval('[(st.map-get [ev-atom "café"] '
                        '[[[ev-atom "café"] [ev-atom "unicode-value"]]] []) '
                        '(st.map-find [ev-int "1"] '
                        '[[[ev-atom "1"] [ev-atom "atom-value"]]] [])]')
        self.assertIn('unicode-value', out)
        self.assertIn('absent', out)

    def test_unknown_tuple_predicate_is_not_assumed_false(self):
        out = self.eval('(st.builtin "Erlang.erlang" "is_tuple" [[ev-var "x"]] [])')
        self.assertIn('blocked', out)

    def test_list_operations_consume_nonlist_refinements(self):
        for name, args in (("hd", '[ev-var "x"]'), ("tl", '[ev-var "x"]'),
                           ("length", '[ev-cons [ev-int "1"] [ev-var "x"]]'),
                           ("++", '[ev-var "x"] [ev-nil]'),
                           ("--", '[ev-nil] [ev-var "x"]')):
            with self.subTest(name=name):
                call = f'(st.builtin "Erlang.erlang" "{name}" [{args}]'
                self.assertIn("blocked", self.eval(call + ' [])'))
                for refinement in ("nonlist", "integer"):
                    result = self.eval(call + f' [["x" {refinement}]])')
                    self.assertEqual(result.strip(), "[error error [ev-atom badarg]]")

    def test_improper_list_and_tuple_wildcard_patterns(self):
        out = self.eval('[(st.match-kind "cons" '
                        '[jo [["kind" "cons"] ["head" [jo [["kind" "wildcard"] ["span" []]]]] '
                        '["tail" [jo [["kind" "var"] ["name" "tail"] ["span" []]]]] ["span" []]]] '
                        '[ev-cons [ev-atom "h"] [ev-atom "improper-tail"]] []) '
                        '(st.builtin "Erlang.erlang" "is_list" '
                        '[[ev-cons [ev-int "1"] [ev-atom "tail"]]] [])]')
        self.assertIn('matched', out)
        self.assertIn('improper-tail', out)
        self.assertIn('true', out)

    def test_list_subtraction_removes_first_exact_occurrence_per_rhs_item(self):
        out = self.eval('(st.builtin "Erlang.erlang" "--" '
                        '[[ev-cons [ev-int "1"] [ev-cons [ev-atom "1"] '
                        '[ev-cons [ev-int "1"] [ev-nil]]]] '
                        '[ev-cons [ev-int "1"] [ev-cons [ev-int "1"] [ev-nil]]]] [])')
        self.assertEqual(out, '[ok [ev-cons [ev-atom 1] [ev-nil]]]\n')

    def test_list_subtraction_blocks_symbolic_equality_and_lists(self):
        out = self.eval('[(st.builtin "Erlang.erlang" "--" '
                        '[[ev-cons [ev-var "x"] [ev-nil]] [ev-cons [ev-int "1"] [ev-nil]]] []) '
                        '(st.builtin "Erlang.erlang" "--" [[ev-var "left"] [ev-nil]] [])]')
        self.assertEqual(out.count('blocked'), 2)

    def test_list_subtraction_rejects_improper_lists(self):
        out = self.eval('[(st.builtin "Erlang.erlang" "--" '
                        '[[ev-cons [ev-int "1"] [ev-atom "tail"]] [ev-nil]] []) '
                        '(st.builtin "Erlang.erlang" "--" '
                        '[[ev-nil] [ev-cons [ev-int "1"] [ev-atom "tail"]]] [])]')
        self.assertEqual(out.count('badarg'), 2)


if __name__ == "__main__":
    unittest.main()
