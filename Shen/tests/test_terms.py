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
             "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/numeric.shen"),
             "-l", str(SHEN / "shen/terms.shen"),
             "-e", f"(do (set *hush* false) (pr {expression}))"],
            capture_output=True, text=True, cwd=ROOT, timeout=20,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_decimal_scaling_splits_quotient_and_remainder_at_the_decimal_place(self):
        actual = self.eval(
            '[(st.short-scaled "123005" -5 -2) '
            ' (st.short-scaled "1000" -5 -2) '
            ' (st.short-scaled "123" -5 -2) '
            ' (st.short-scaled "123" -5 -1) '
            ' (st.short-scaled "123" -2 -5)]'
        )
        self.assertEqual(actual.strip(), '[[123 5 1000] [1 0 1000] [0 123 1000] '
                                        '[0 123 10000] [123000 0 1]]')

    def test_short_format_midpoint_ties_agree_with_exact_decimal_conversion(self):
        for fraction, expected_tie in (("0", "true"), ("1", "false"), ("2", "true")):
            with self.subTest(fraction=fraction):
                actual = self.eval(f'''
                  (let Exponent "1023"
                       Fraction "{fraction}"
                       Window (st.short-window (sn.float-dyadic jfalse Exponent Fraction) Exponent Fraction)
                       Matches (/. Endpoint
                         (let Digits (hd Endpoint) Shift (hd (tl Endpoint))
                              Parsed (sn.decimal-to-float jfalse Digits (st.signed-small-decimal Shift))
                              RoundsBack (= Parsed [ok [ev-float jfalse Exponent Fraction]])
                           [(st.short-roundtrips Digits Shift Window) RoundsBack]))
                    (map Matches [(hd Window) (hd (tl Window))]))
                ''')
                self.assertEqual(actual.strip(), f"[[{expected_tie} {expected_tie}] [{expected_tie} {expected_tie}]]")

    def test_size_counts_only_complete_bytes_or_tuple_arity(self):
        for operand, expected in (('[ev-tuple [[ev-nil] [ev-nil]]]', '[ok [ev-int 2]]'),
                                  ('[ev-bitstring ["255" "128"] "1"]', '[ok [ev-int 1]]'),
                                  ('[ev-bitstring ["255" "128"] "0"]', '[ok [ev-int 2]]'),
                                  ('[ev-int "4"]', '[error error [ev-atom badarg]]')):
            with self.subTest(operand=operand):
                self.assertEqual(self.eval(f'(st.builtin "Erlang.erlang" "size" [{operand}] [])').strip(),
                                 expected)
        self.assertIn("blocked", self.eval('(st.builtin "Erlang.erlang" "size" [[ev-var "x"]] [])'))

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

    def test_mc_refill_does_not_accept_a_forged_pair_list(self):
        out = self.eval('(st.builtin "Erlang.erts_internal" "mc_refill" '
                        '[[ev-cons [ev-tuple [[ev-atom "a"] [ev-int "1"]]] [ev-nil]]] [])')
        self.assertIn('[blocked', out)
        self.assertNotIn('[ok [ev-tuple', out)
        self.assertNotIn('later', out)

    def test_map_update_take_and_merge_respect_visible_bindings(self):
        key = '[ev-atom "k"]'
        left = f'[ev-map [[{key} [ev-int "1"]] [{key} [ev-int "9"]]]]'
        right = f'[ev-map [[{key} [ev-int "2"]]]]'
        out = self.eval(
            f'[(st.builtin "Erlang.maps" "new" [] []) '
            f'(st.builtin "Erlang.maps" "take" [{key} {left}] []) '
            f'(st.builtin "Erlang.maps" "update" [{key} [ev-int "3"] [ev-map []]] []) '
            f'(st.builtin "Erlang.maps" "take" [{key} [ev-map []]] []) '
            f'(let Result (st.builtin "Erlang.maps" "merge" [{left} {right}] []) '
            f'     (st.map-get {key} (hd (tl (hd (tl Result)))) [])) '
            f'(let Result '
            f'     (st.builtin "Erlang.maps" "update" [{key} [ev-int "3"] {left}] []) '
            f'     (st.map-get {key} (hd (tl (hd (tl Result)))) []))]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-map []]] [ok [ev-tuple [[ev-int 1] [ev-map []]]]] '
            '[error error [ev-tuple [[ev-atom badkey] [ev-atom k]]]] '
            '[ok [ev-atom error]] [ok [ev-int 2]] [ok [ev-int 3]]]',
        )

    def test_version_two_sets_preserve_exact_membership(self):
        out = self.eval(
            '(let Options [ev-cons [ev-tuple [[ev-atom "version"] [ev-int "2"]]] [ev-nil]] '
            '     Elements [ev-cons [ev-int "1"] [ev-cons [ev-float jfalse "1023" "0"] '
            '              [ev-cons [ev-int "1"] [ev-nil]]]] '
            '     Left (hd (tl (st.builtin "Erlang.sets" "from_list" [Elements Options] []))) '
            '     Right [ev-map [[[ev-int "1"] [ev-nil]]]] '
            '     Union (hd (tl (st.builtin "Erlang.sets" "union" [Left Right] []))) '
            '     Intersection (hd (tl (st.builtin "Erlang.sets" "intersection" [Left Right] []))) '
            '     Difference (hd (tl (st.builtin "Erlang.sets" "subtract" [Left Right] []))) '
            '  [(st.builtin "Erlang.sets" "new" [Options] []) '
            '   (st.builtin "Erlang.sets" "size" [Union] []) '
            '   (st.builtin "Erlang.sets" "is_element" [[ev-int "1"] Intersection] []) '
            '   (st.builtin "Erlang.sets" "is_element" [[ev-int "1"] Difference] []) '
            '   (st.builtin "Erlang.sets" "is_element" [[ev-float jfalse "1023" "0"] Difference] []) '
            '   (st.builtin "Erlang.sets" "is_subset" [Right Left] []) '
            '   (st.builtin "Erlang.sets" "is_subset" [Left Right] []) '
            '   (st.builtin "Erlang.sets" "new" [[ev-nil]] [])])'
        )
        self.assertTrue(out.startswith(
            '[[ok [ev-map []]] [ok [ev-int 2]] [ok [ev-atom true]] [ok [ev-atom false]] '
            '[ok [ev-atom true]] [ok [ev-atom true]] [ok [ev-atom false]] [blocked'
        ), out)

    def test_version_two_set_options_respect_the_first_version_property(self):
        version_two = '[ev-tuple [[ev-atom "version"] [ev-int "2"]]]'
        trailing = f'[ev-cons {version_two} [ev-atom "improper"]]'
        ignored = f'[ev-cons [ev-atom "other"] {trailing}]'
        version_one = f'[ev-cons [ev-tuple [[ev-atom "version"] [ev-int "1"]]] {trailing}]'
        bare_key = f'[ev-cons [ev-atom "version"] {trailing}]'
        wrong_arity = (
            f'[ev-cons [ev-tuple [[ev-atom "version"] [ev-int "2"] [ev-nil]]] {trailing}]'
        )
        unknown_key = f'[ev-cons [ev-tuple [[ev-var "key"] [ev-int "1"]]] {trailing}]'
        out = self.eval(
            f'[(st.builtin "Erlang.sets" "new" [{ignored}] []) '
            f' (st.builtin "Erlang.sets" "from_list" [[ev-cons [ev-atom "a"] [ev-nil]] {ignored}] []) '
            f' (st.builtin "Erlang.sets" "new" [{version_one}] []) '
            f' (st.builtin "Erlang.sets" "new" [{bare_key}] []) '
            f' (st.builtin "Erlang.sets" "new" [{wrong_arity}] []) '
            f' (st.builtin "Erlang.sets" "new" [{unknown_key}] [])]'
        )
        self.assertTrue(out.startswith('[[ok [ev-map []]] [ok [ev-map [[[ev-atom a] [ev-nil]]]]]'), out)
        self.assertEqual(out.count('[blocked '), 4, out)

    def test_map_enumeration_requires_order_independent_results(self):
        first = '[[ev-atom "a"] [ev-int "1"]]'
        shadow = '[[ev-atom "a"] [ev-int "9"]]'
        same = '[[ev-atom "b"] [ev-int "1"]]'
        different = '[[ev-atom "b"] [ev-int "2"]]'
        out = self.eval(
            f'[(st.builtin "Erlang.maps" "keys" [[ev-map []]] []) '
            f'(st.builtin "Erlang.maps" "to_list" [[ev-map [{first} {shadow}]]] []) '
            f'(st.builtin "Erlang.maps" "values" [[ev-map [{first} {same} {shadow}]]] []) '
            f'(st.builtin "Erlang.maps" "keys" [[ev-map [{first} {same}]]] []) '
            f'(st.builtin "Erlang.maps" "values" [[ev-map [{first} {different}]]] []) '
            f'(st.builtin "Erlang.maps" "to_list" [[ev-int "0"]] [])]'
        )
        self.assertIn('[ok [ev-nil]]', out)
        self.assertIn('[ok [ev-cons [ev-tuple [[ev-atom a] [ev-int 1]]] [ev-nil]]]', out)
        self.assertIn('[ok [ev-cons [ev-int 1] [ev-cons [ev-int 1] [ev-nil]]]]', out)
        self.assertEqual(out.count('blocked'), 2)
        self.assertIn('[error error [ev-tuple [[ev-atom badmap] [ev-int 0]]]]', out)

    def test_map_from_keys_distinguishes_exact_keys_and_rejects_improper_lists(self):
        out = self.eval(
            '[(let Result (st.builtin "Erlang.maps" "from_keys" '
            '   [[ev-cons [ev-int "1"] [ev-cons [ev-atom "1"] '
            '    [ev-cons [ev-int "1"] [ev-nil]]]] [ev-atom "value"]] []) '
            '   (st.map-size-result (hd (tl (hd (tl Result)))))) '
            ' (st.builtin "Erlang.maps" "from_keys" '
            '   [[ev-cons [ev-int "1"] [ev-atom "tail"]] [ev-atom "value"]] []) '
            ' (st.builtin "Erlang.maps" "from_keys" '
            '   [[ev-cons [ev-int "1"] [ev-var "tail"]] [ev-atom "value"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-int 2]] [error error [ev-atom badarg]] '
            '[blocked symbolic map keys list is undecided]]',
        )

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

    def test_list_reverse_and_exact_member_handle_improper_tails(self):
        out = self.eval(
            '[(st.builtin "Erlang.lists" "reverse" '
            ' [[ev-cons [ev-int "1"] [ev-cons [ev-int "2"] [ev-nil]]] [ev-atom "tail"]] []) '
            '(st.builtin "Erlang.lists" "reverse" '
            ' [[ev-cons [ev-int "1"] [ev-atom "tail"]] [ev-nil]] []) '
            '(st.builtin "Erlang.lists" "member" '
            ' [[ev-int "1"] [ev-cons [ev-int "1"] [ev-atom "tail"]]] []) '
            '(st.builtin "Erlang.lists" "member" '
            ' [[ev-atom "1"] [ev-cons [ev-int "1"] [ev-atom "tail"]]] []) '
            '(st.builtin "Erlang.lists" "member" '
            ' [[ev-var "x"] [ev-cons [ev-int "1"] [ev-nil]]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-cons [ev-int 2] [ev-cons [ev-int 1] [ev-atom tail]]]] '
            '[error error [ev-atom badarg]] [ok [ev-atom true]] '
            '[error error [ev-atom badarg]] [blocked symbolic membership equality is undecided]]',
        )

    def test_list_key_search_checks_otp_position_bounds_and_returns_first_match(self):
        out = self.eval(
            '[(st.builtin "Erlang.lists" "keyfind" '
            ' [[ev-atom "k"] [ev-int "2"] [ev-cons [ev-atom "skip"] '
            ' [ev-cons [ev-tuple [[ev-int "1"] [ev-atom "k"]]] [ev-atom "tail"]]]] []) '
            '(st.builtin "Erlang.lists" "keymember" '
            ' [[ev-atom "k"] [ev-int "1"] [ev-cons [ev-tuple [[ev-atom "k"]]] [ev-nil]]] []) '
            '(st.builtin "Erlang.lists" "keyfind" '
            ' [[ev-atom "k"] [ev-int "576460752303423487"] [ev-nil]] []) '
            '(st.builtin "Erlang.lists" "keyfind" '
            ' [[ev-atom "k"] [ev-int "576460752303423488"] [ev-nil]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-tuple [[ev-int 1] [ev-atom k]]]] [ok [ev-atom true]] '
            '[ok [ev-atom false]] [error error [ev-atom badarg]]]',
        )

    def test_node_queries_distinguish_local_identity_from_invalid_and_symbolic_inputs(self):
        out = self.eval(
            '[(st.builtin "Erlang.erlang" "node" [] []) '
            '(st.builtin "Erlang.erlang" "node" [[ev-pid "root"]] []) '
            '(st.builtin "Erlang.erlang" "node" [[ev-reference "1"]] []) '
            '(st.builtin "Erlang.erlang" "node" [[ev-atom "root"]] []) '
            '(st.builtin "Erlang.erlang" "node" [[ev-var "x"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-atom nonode@nohost]] [ok [ev-atom nonode@nohost]] '
            '[ok [ev-atom nonode@nohost]] [error error [ev-atom badarg]] '
            '[blocked symbolic node argument is undecided]]',
        )

    def test_elixir_field_helpers_preserve_error_shape_and_block_unknown_receivers(self):
        out = self.eval(
            '[(st.builtin "Erlang.elixir_erl_pass" "no_parens_remote" '
            ' [[ev-map []] [ev-atom "field"]] []) '
            '(st.builtin "Erlang.elixir_erl_pass" "no_parens_remote" '
            ' [[ev-int "2"] [ev-atom "field"]] []) '
            '(st.builtin "Erlang.elixir_erl_pass" "no_parens_remote" '
            ' [[ev-var "receiver"] [ev-atom "field"]] []) '
            '(st.builtin "Erlang.elixir_erl_pass" "parens_map_field" '
            ' [[ev-atom "field"] [ev-int "4"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-tuple [[ev-atom error] [ev-tuple [[ev-atom badkey] '
            '[ev-atom field] [ev-map []]]]]]] '
            '[ok [ev-tuple [[ev-atom error] [ev-tuple [[ev-atom badmap] [ev-int 2]]]]]] '
            '[blocked symbolic Elixir field receiver is undecided] [ok [ev-int 4]]]',
        )

    def test_term_order_propagates_refinements_through_structures(self):
        out = self.eval(
            '(let Tail [ev-var "tail"] Zero [ev-int "0"] C [["tail" binary]] '
            '  [(st.order-in-context [ev-tuple [Tail]] [ev-tuple [Zero]] false C) '
            '   (st.order-in-context [ev-cons Tail [ev-nil]] [ev-cons Zero [ev-nil]] false C) '
            '   (st.order-in-context [ev-map [[Tail Zero]]] [ev-map [[Zero Zero]]] false C) '
            '   (st.order-in-context [ev-map [[Zero Tail]]] [ev-map [[Zero Zero]]] false C) '
            '   (st.order-in-context [ev-tuple [Tail]] [ev-tuple [Zero]] false []) '
            '   (st.order-in-context [ev-tuple [Tail]] [ev-tuple [Zero]] false [["tail" float]])])'
        )
        self.assertEqual(out.strip(), '[gt gt gt gt unknown unknown]')

    def test_term_order_compares_nested_data_with_exact_map_keys(self):
        comparisons = (
            '([ev-atom "a"] [ev-atom "café"] false)',
            '([ev-tuple [[ev-int "2"]]] [ev-tuple [[ev-int "1"] [ev-int "2"]]] false)',
            '([ev-cons [ev-atom "x"] [ev-atom "a"]] [ev-cons [ev-atom "x"] [ev-atom "b"]] false)',
            '([ev-bitstring ["97"] "0"] [ev-bitstring ["97" "0"] "1"] false)',
            '([ev-map [[[ev-int "2"] [ev-atom "x"]]]] '
            ' [ev-map [[[ev-float jfalse "1023" "0"] [ev-atom "x"]]]] false)',
            '([ev-map [[[ev-atom "a"] [ev-int "1"]] [[ev-atom "a"] [ev-int "9"]]]] '
            ' [ev-map [[[ev-atom "a"] [ev-float jfalse "1023" "0"]]]] false)',
            '([ev-map [[[ev-atom "b"] [ev-int "9"]] [[ev-atom "a"] [ev-int "1"]]]] '
            ' [ev-map [[[ev-atom "a"] [ev-int "2"]] [[ev-atom "b"] [ev-int "0"]]]] false)',
            '([ev-reference "1"] [ev-reference "2"] false)',
        )
        forms = " ".join(f"(st.order {args[1:-1]})" for args in comparisons)
        self.assertEqual(self.eval(f"[{forms}]").strip(), "[lt lt lt lt lt eq lt unknown]")

    def test_portable_hash_matches_pinned_otp_for_concrete_terms(self):
        terms = (
            '[ev-int "0"]', '[ev-int "-1"]', '[ev-int "-134217728"]', '[ev-int "134217728"]',
            f'[ev-int "{2**130}"]', f'[ev-int "{-(2**130)}"]',
            '[ev-float jfalse "1023" "2251799813685248"]', '[ev-float jtrue "0" "0"]',
            '[ev-nil]', '[ev-atom "é"]', '[ev-atom "Ā"]', '[ev-bitstring [] "0"]',
            '[ev-bitstring ["128"] "1"]',
            '[ev-bitstring ["0" "1" "2" "3" "4" "5" "6" "7" "8" "9" "10" "11" "12"] "0"]',
            '[ev-cons [ev-int "1"] [ev-cons [ev-int "2"] [ev-cons [ev-int "3"] '
            '[ev-cons [ev-int "4"] [ev-cons [ev-int "5"] [ev-atom "tail"]]]]]]',
            '[ev-tuple [[ev-atom "x"] [ev-nil] [ev-cons [ev-int "255"] [ev-cons [ev-int "256"] [ev-nil]]]]]',
            '[ev-map [[[ev-int "1"] [ev-atom "a"]] [[ev-float jfalse "1023" "0"] [ev-atom "b"]]]]',
        )
        expected = (3175731469, 1117813597, 874979335, 2562491755, 1200553429, 552595767,
                    2023646235, 423528920, 3468870702, 233, 3264, 147926629, 3994547237,
                    3937812469, 2024414587, 3941461483, 2632281952)
        for term, word in zip(terms, expected, strict=True):
            with self.subTest(term=term):
                self.assertEqual(
                    self.eval(f'(st.builtin "Erlang.erlang" "phash2" [{term} [ev-int "4294967296"]] [])').strip(),
                    f'[ok [ev-int {word}]]',
                )
        self.assertEqual(self.eval('(st.builtin "Erlang.erlang" "phash2" [[ev-int "0"]] [])').strip(),
                         f'[ok [ev-int {expected[0] & ((1 << 27) - 1)}]]')
        self.assertIn("blocked", self.eval('(st.builtin "Erlang.erlang" "phash2" [[ev-pid "root"]] [])'))

    def test_raise_stacktrace_validation_preserves_result_and_exception_classes(self):
        frame = '[ev-tuple [[ev-atom "m"] [ev-atom "f"] [ev-int "1"]]]'
        invalid_frame = '[ev-tuple [[ev-atom "m"] [ev-atom "f"] [ev-int "1"] [ev-int "0"]]]'
        cases = (
            (f'[ev-atom "throw"] [ev-atom "reason"] [ev-cons {frame} [ev-nil]]',
             '[error throw [ev-atom reason]]'),
            (f'[ev-atom "exit"] [ev-atom "reason"] [ev-cons {invalid_frame} [ev-nil]]',
             '[ok [ev-atom badarg]]'),
            (f'[ev-atom "error"] [ev-atom "reason"] [ev-cons {frame} [ev-atom "tail"]]',
             '[ok [ev-atom badarg]]'),
            ('[ev-atom "invalid"] [ev-atom "reason"] [ev-var "trace"]',
             '[ok [ev-atom badarg]]'),
            ('[ev-atom "error"] [ev-atom "reason"] [ev-var "trace"]',
             '[blocked symbolic stacktrace is undecided]'),
        )
        for args, expected in cases:
            self.assertEqual(self.eval(f'(st.builtin "Erlang.erlang" "raise" [{args}] [])').strip(),
                             expected)

    def test_math_rounding_returns_floats_and_preserves_negative_zero(self):
        out = self.eval(
            '[(st.builtin "Erlang.math" "ceil" [[ev-float jtrue "1021" "0"]] []) '
            '(st.builtin "Erlang.math" "floor" [[ev-float jtrue "1021" "0"]] []) '
            '(st.builtin "Erlang.math" "floor" [[ev-float jtrue "0" "0"]] []) '
            '(st.builtin "Erlang.math" "floor" [[ev-int "9007199254740993"]] []) '
            f'(st.builtin "Erlang.math" "ceil" [[ev-int "{2**1024}"]] []) '
            '(st.builtin "Erlang.math" "floor" [[ev-atom "invalid"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-float jtrue 0 0]] [ok [ev-float jtrue 1023 0]] '
            '[ok [ev-float jtrue 0 0]] [ok [ev-float jfalse 1076 0]] '
            '[error error [ev-atom badarith]] [error error [ev-atom badarg]]]',
        )

    def test_binary_to_float_uses_exact_decimal_rounding_and_rejects_bad_syntax(self):
        import math
        import struct

        cases = ("+1.0E+3", "-0.0", "-1.0e-999999999999999999999",
                 "4.9406564584124654e-324", "2.4703282292062327e-324",
                 "9007199254740993.0", "9007199254740995.0",
                 "1.7976931348623157e308", "1.7976931348623159e308",
                 "", "1", ".5", "1.", "1.0e+", " 1.0", "1.0x", "--1.0")
        for source in cases:
            data = " ".join(f'"{byte}"' for byte in source.encode("ascii"))
            expression = f'(st.builtin "Erlang.erlang" "binary_to_float" [[ev-bitstring [{data}] "0"]] [])'
            expected = "[error error [ev-atom badarg]]"
            if source in cases[:9]:
                value = float(source)
                if math.isfinite(value):
                    bits = int.from_bytes(struct.pack(">d", value), "big")
                    sign = "jtrue" if bits >> 63 else "jfalse"
                    expected = f"[ok [ev-float {sign} {(bits >> 52) & 2047} {bits & ((1 << 52) - 1)}]]"
            with self.subTest(source=source):
                self.assertEqual(self.eval(expression).strip(), expected)

    def test_binary_encode_unsigned_and_last(self):
        out = self.eval(
            '[(st.builtin "Erlang.binary" "encode_unsigned" [[ev-int "0"]] []) '
            '(st.builtin "Erlang.binary" "encode_unsigned" '
            ' [[ev-int "18446744073709551617"]] []) '
            '(st.builtin "Erlang.binary" "encode_unsigned" [[ev-int "-1"]] []) '
            '(st.builtin "Erlang.binary" "last" [[ev-bitstring ["1" "255"] "0"]] []) '
            '(st.builtin "Erlang.binary" "last" [[ev-bitstring [] "0"]] []) '
            '(st.builtin "Erlang.binary" "last" [[ev-bitstring ["128"] "1"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-bitstring [0] 0]] [ok [ev-bitstring [1 0 0 0 0 0 0 0 1] 0]] '
            '[error error [ev-atom badarg]] [ok [ev-int 255]] '
            '[error error [ev-atom badarg]] [error error [ev-atom badarg]]]',
        )

    def test_binary_match_uses_leftmost_longest_with_absolute_scope(self):
        subject = '[ev-bitstring ["97" "98" "97" "98"] "0"]'
        short = '[ev-bitstring ["97"] "0"]'
        long = '[ev-bitstring ["97" "98"] "0"]'
        pattern = f'[ev-cons {short} [ev-cons {long} [ev-nil]]]'
        scope = '[ev-tuple [[ev-atom "scope"] [ev-tuple [[ev-int "4"] [ev-int "-2"]]]]]'
        invalid = '[ev-tuple [[ev-atom "scope"] [ev-tuple [[ev-int "10"] [ev-int "0"]]]]]'
        out = self.eval(
            f'[(st.builtin "Erlang.binary" "match" [{subject} {pattern}] []) '
            f'(st.builtin "Erlang.binary" "match" [{subject} {pattern} '
            f' [ev-cons {scope} [ev-nil]]] []) '
            f'(st.builtin "Erlang.binary" "match" [{subject} {pattern} '
            f' [ev-cons {invalid} [ev-cons {scope} [ev-nil]]]] []) '
            f'(st.builtin "Erlang.binary" "match" [{subject} [ev-bitstring ["99"] "0"]] []) '
            f'(st.builtin "Erlang.binary" "match" [{subject} [ev-bitstring [] "0"]] [])]'
        )
        self.assertEqual(
            out.strip(),
            '[[ok [ev-tuple [[ev-int 0] [ev-int 2]]]] '
            '[ok [ev-tuple [[ev-int 2] [ev-int 2]]]] [error error [ev-atom badarg]] '
            '[ok [ev-atom nomatch]] [error error [ev-atom badarg]]]',
        )

    def test_binary_split_keeps_bytes_outside_scope_and_trims_empty_parts(self):
        subject = '[ev-bitstring ["97" "98" "97" "98" "97"] "0"]'
        pattern = '[ev-bitstring ["97"] "0"]'
        scope = '[ev-tuple [[ev-atom "scope"] [ev-tuple [[ev-int "5"] [ev-int "-3"]]]]]'
        invalid = '[ev-tuple [[ev-atom "scope"] [ev-tuple [[ev-int "10"] [ev-int "0"]]]]]'
        global_option = '[ev-atom "global"]'
        trim = '[ev-atom "trim"]'
        trim_all = '[ev-atom "trim_all"]'
        cases = (
            ((), [[], [98, 97, 98, 97]]),
            ((global_option,), [[], [98], [98], []]),
            ((global_option, trim), [[], [98], [98]]),
            ((trim_all, trim, global_option), [[98], [98]]),
            ((scope,), [[97, 98], [98, 97]]),
            ((invalid, scope), None),
        )
        for options, parts in cases:
            with self.subTest(options=options):
                options_term = '[ev-nil]'
                for option in reversed(options):
                    options_term = f'[ev-cons {option} {options_term}]'
                args = f'{subject} {pattern}'
                if options:
                    args += f' {options_term}'
                result = self.eval(f'(st.builtin "Erlang.binary" "split" [{args}] [])')
                if parts is None:
                    expected = '[error error [ev-atom badarg]]'
                else:
                    tail = '[ev-nil]'
                    for part in reversed(parts):
                        data = " ".join(map(str, part))
                        tail = f'[ev-cons [ev-bitstring [{data}] 0] {tail}]'
                    expected = f'[ok {tail}]'
                self.assertEqual(result.strip(), expected)

    def test_bitstring_predicates_sizes_and_exact_equality(self):
        out = self.eval('[(sr.builtin "is_bitstring" [[ev-bitstring ["160"] "3"]] []) '
                        '(sr.builtin "is_binary" [[ev-bitstring ["160"] "3"]] []) '
                        '(sr.builtin "is_binary" [[ev-bitstring ["160"] "0"]] []) '
                        '(sr.builtin "bit_size" [[ev-bitstring ["160"] "3"]] []) '
                        '(sr.builtin "byte_size" [[ev-bitstring ["160"] "3"]] []) '
                        '(sr.equal [ev-bitstring ["160"] "3"] [ev-bitstring ["160"] "3"] [] true) '
                        '(sr.equal [ev-bitstring ["160"] "3"] [ev-bitstring ["160"] "2"] [] true)]')
        self.assertIn('[ok [ev-atom true]]', out)
        self.assertIn('[ok [ev-atom false]]', out)
        self.assertIn('[ok [ev-int 3]]', out)
        self.assertIn('[ok [ev-int 1]]', out)
        self.assertIn('yes no]', out)

    def test_symbolic_bitstring_queries_block_and_nonbitstring_size_raises(self):
        out = self.eval('[(sr.builtin "is_bitstring" [[ev-var "x"]] []) '
                        '(sr.builtin "bit_size" [[ev-var "x"]] []) '
                        '(sr.builtin "bit_size" [[ev-int "1"]] [])]')
        self.assertEqual(out.count('blocked'), 2)
        self.assertIn('badarg', out)
        self.assertEqual(self.eval(
            '(let Size (hd (tl (sr.builtin "bit_size" [[ev-var "x"]] [["x" unaligned-bitstring]]))) '
            '  [(sr.builtin "is_integer" [Size] []) '
            '   (st.builtin "Erlang.erlang" "is_float" [Size] []) '
            '   (sr.builtin "is_bitstring" [Size] [])])'
        ).strip(), '[[ok [ev-atom true]] [ok [ev-atom false]] [ok [ev-atom false]]]')

    def test_positive_type_refinements_resolve_disjoint_guards(self):
        guards = ('is_atom', 'is_boolean', 'is_function', 'is_list', 'is_map',
                  'is_number', 'is_pid', 'is_port', 'is_reference', 'is_tuple')
        for refinement in ('integer', 'float', 'binary', 'unaligned-bitstring'):
            expressions = [
                f'(st.builtin "Erlang.erlang" "{guard}" [[ev-var "x"]] [["x" {refinement}]])'
                for guard in guards
            ]
            counts_as_number = refinement in ('integer', 'float')
            expected = [
                '[ok [ev-atom true]]' if counts_as_number and guard == 'is_number'
                else '[ok [ev-atom false]]'
                for guard in guards
            ]
            with self.subTest(refinement=refinement):
                self.assertEqual(self.eval('[' + ' '.join(expressions) + ']').strip(),
                                 '[' + ' '.join(expected) + ']')
        self.assertIn('blocked', self.eval(
            '(st.builtin "Erlang.erlang" "is_number" [[ev-var "x"]] [["x" noninteger]])'
        ))

    def test_bitstring_literal_validation_checks_bytes_partial_padding_and_empty(self):
        valid = ('[jo [["kind" "bitstring"] ["bytes" [ja [[ji "160"]]]] '
                 '["last_bits" [ji "3"]] ["span" []]]]')
        invalid_values = (
            '[jo [["kind" "bitstring"] ["bytes" [ja [[ji "256"]]]] '
            '["last_bits" [ji "0"]] ["span" []]]]',
            '[jo [["kind" "bitstring"] ["bytes" [ja [[ji "161"]]]] '
            '["last_bits" [ji "3"]] ["span" []]]]',
            '[jo [["kind" "bitstring"] ["bytes" [ja []]] '
            '["last_bits" [ji "1"]] ["span" []]]]')
        self.assertIn('true', self.eval(f'(st.value-kind! "bitstring" {valid} [])'))
        for value in invalid_values:
            with self.subTest(value=value):
                result = subprocess.run(
                    [str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"),
                     "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/numeric.shen"),
                     "-l", str(SHEN / "shen/terms.shen"),
                     "-e", f'(do (set *hush* false) (pr (st.value-kind! "bitstring" {value} [])))'],
                    capture_output=True, text=True, cwd=ROOT, timeout=20,
                )
                self.assertNotEqual(result.returncode, 0)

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
