"""Exact decimal INTEGER arithmetic tests against the real Shen/JIT runtime."""
from __future__ import annotations

from pathlib import Path
import random
import struct
import subprocess
import tempfile
import os
import unittest

from test_kernel import HOST, ROOT, SHEN, MODULES
from test_self_kill_exact_transport import runner


def _literal(n: int) -> str:
    return str(n)


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class NumericPrimitiveTests(unittest.TestCase):
    def expr(self, expr: str) -> str:
        loads = [flag for source in MODULES for flag in ("-l", str(SHEN / "shen" / source))]
        result = subprocess.run(
            [str(HOST), "eval", "-q", *loads,
             "-e", f"(do (set *hush* false) (pr {expr}))"],
            cwd=ROOT, capture_output=True, text=True, timeout=20,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout + result.stderr

    def call(self, name: str, *values: str) -> str:
        args = " ".join(f'[ev-int "{v}"]' for v in values)
        return self.expr(f'(sn.builtin "{name}" [{args}] [])')

    def assert_int_result(self, name: str, args: tuple[int, ...], expected: int) -> None:
        output = self.call(name, *map(_literal, args))
        self.assertIn(f"[ev-int {expected}]", output, output)

    def assert_bool_result(self, name: str, args: tuple[int, int], expected: bool) -> None:
        output = self.call(name, *map(_literal, args))
        atom = "true" if expected else "false"
        self.assertIn(f"[ev-atom {atom}]", output, output)

    def test_integer_sign_comparisons_and_symbolic_zero_divisors(self):
        variable = '[ev-var "n"]'
        zero = '[ev-int "0"]'
        for sign in ("negative-integer", "nonnegative-integer"):
            negative = sign == "negative-integer"
            context = f'[["n" {sign}]]'
            comparisons = (
                ("<", variable, zero, negative), (">", zero, variable, negative),
                (">=", variable, zero, not negative), ("=<", zero, variable, not negative),
            )
            for op, left, right, expected in comparisons:
                with self.subTest(op=op, sign=sign):
                    atom = "true" if expected else "false"
                    self.assertEqual(self.expr(f'(sn.builtin "{op}" [{left} {right}] {context})').strip(),
                                     f"[ok [ev-atom {atom}]]")
        for op in ("div", "rem"):
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{variable} {zero}] [])').strip(),
                             "[error error [ev-atom badarith]]")

    def test_bounded_integer_predicate_uses_refinements(self):
        for context, result in (
            ('[["n" integer] [integer-bound "n" "0" at-least] [integer-bound "n" "24" below]]',
             "[ok [ev-atom true]]"),
            ('[["n" integer] [integer-bound "n" "24" at-least]]', "[ok [ev-atom false]]"),
            ('[["n" integer] [integer-bound "n" "0" below]]', "[ok [ev-atom false]]"),
            ('[["n" integer]]', "[blocked symbolic bounded integer test is undecided]"),
            ('[[integer-bound "n" "0" at-least] [integer-bound "n" "24" below]]',
             "[blocked symbolic bounded integer test is undecided]"),
        ):
            with self.subTest(context=context):
                self.assertEqual(self.expr(
                    f'(st.integer-within [ev-var "n"] [ev-int "0"] [ev-int "23"] {context})'
                ).strip(), result)

    def test_native_bounded_integer_refinements(self):
        ygg = Path(os.environ.get("LYNX_SHEN_YGGDRASIL", SHEN / ".tools/yggdrasil")).resolve()
        if not ygg.is_dir():
            self.skipTest("set LYNX_SHEN_YGGDRASIL to pinned Yggdrasil")
        self.assertEqual(runner.run(["git", "rev-parse", "HEAD"], cwd=ygg).strip(),
                         runner.LOCK["yggdrasil"]["commit"])
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            wrapper = directory / "bounds.shen"
            contexts = [
                '[["n" integer] [integer-bound "n" "0" at-least] [integer-bound "n" "24" below]]',
                '[["n" integer] [integer-bound "n" "24" at-least]]',
                '[["n" integer] [integer-bound "n" "0" below]]',
                '[["n" integer]]',
                '[[integer-bound "n" "0" at-least] [integer-bound "n" "24" below]]',
            ]
            wrapper.write_text(
                "".join(f"(load {runner.quoted(SHEN / 'shen' / module)})\n" for module in MODULES)
                + "".join(f'(output "~A~%" (st.integer-within [ev-var "n"] [ev-int "0"] '
                          f'[ev-int "23"] {context}))\n' for context in contexts)
                + '(output "~A~%" (sn.integer-expression-cut [ev-var [integer-tdiv [ev-var "n"] [ev-int "60"]]] "120" '
                  '[["n" integer] [integer-bound "n" "3600" at-least] [integer-bound "n" "7200" below]]))\n'
                + '(output "~A~%" (sc.join-symbolic-byte-suffix [ok [ev-var "acc"]] [ok [ev-bitstring ["65" "66"] "0"]]))\n'
            )
            sliced = directory / "slice"
            sliced.mkdir()
            runner.run([HOST, "eval", "-q", "-l", "yggdrasil.shen", "-e",
                        f"(yggdrasil.shake [{runner.quoted(wrapper)}] {runner.quoted(sliced)})"],
                       cwd=ygg, timeout=300)
            manifest = (sliced / "yggdrasil.manifest.txt").read_text()
            self.assertIn("cannot-reach=eval\n", manifest)
            binary = directory / "bounds"
            runner.run(["bash", ygg / "builders/jit/build.sh", sliced, binary],
                       cwd=ygg, env=dict(os.environ, SHEN_JIT=str(HOST.resolve().parent.parent)),
                       timeout=300)
            self.assertEqual(runner.run([binary]).splitlines(), [
                "[ok [ev-atom true]]", "[ok [ev-atom false]]", "[ok [ev-atom false]]",
                "[blocked symbolic bounded integer test is undecided]",
                "[blocked symbolic bounded integer test is undecided]",
                "below", "[ok [ev-var [byte-suffix [ev-var acc] [65 66]]]]",
            ])

    def test_common_integer_prefix_and_nested_cancellation(self):
        base, delta, step = '[ev-var "a"]', '[ev-var "d"]', '[ev-var "s"]'
        minus_base = f'[ev-var [integer-negation {base}]]'
        minus_step = f'[ev-var [integer-negation {step}]]'
        left, right = f'[ev-add {base} {minus_step}]', f'[ev-add {base} {delta}]'
        pos = '[["a" integer] ["d" integer] ["s" integer] [integer-bound "d" "0" at-least] [integer-bound "s" "1" at-least]]'
        neg = '[["a" integer] ["d" integer] ["s" integer] [integer-bound "d" "1" below] [integer-bound "s" "0" below]]'
        for op, context in (("=<", pos), (">=", neg)):
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{left} {right}] {context})').strip(),
                             "[ok [ev-atom true]]")
        for op, context in ((">", pos), ("<", neg)):
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{left} {right}] {context})').strip(),
                             "[ok [ev-atom false]]")
        untyped = '[["d" integer] ["s" integer] [integer-bound "d" "0" at-least] [integer-bound "s" "1" at-least]]'
        self.assertNotIn("[ok [ev-atom true]]", self.expr(f'(sn.builtin "=<" [{left} {right}] {untyped})'))
        expression = f'[ev-add {delta} [ev-add {minus_base} {step}]]'
        self.assertEqual(self.expr(f'(sn.add-normal {base} {expression})').strip(),
                         "[ev-add [ev-var d] [ev-var s]]")

    def test_exact_scoped_expression_relation_projects_sequence_guard(self):
        first, step, last = '[ev-var "first"]', '[ev-var "step"]', '[ev-var "last"]'
        boundary = f'[ev-add {first} [ev-var [integer-negation {step}]]]'
        typed = '[["first" integer] ["step" integer] ["last" integer]]'
        for relation, op, expected in (
            ("below", "=<", "true"), ("below", ">=", "false"),
            ("at-least", ">=", "true"), ("at-least", "<", "false"),
        ):
            context = f'[[integer-expression-relation {boundary} {last} {relation}] | {typed}]'
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{boundary} {last}] {context})').strip(),
                             f"[ok [ev-atom {expected}]]")
        forward = f'[[integer-expression-relation {boundary} {last} below] | {typed}]'
        self.assertEqual(self.expr(f'(sn.builtin ">" [{last} {boundary}] {forward})').strip(),
                         "[ok [ev-atom true]]")
        different = f'[ev-add {first} {step}]'
        self.assertNotIn("[ok [ev-atom true]]",
                         self.expr(f'(sn.builtin "=<" [{different} {last}] {forward})'))
        untyped = f'[[integer-expression-relation {boundary} {last} below]]'
        self.assertNotIn("[ok [ev-atom true]]",
                         self.expr(f'(sn.builtin "=<" [{boundary} {last}] {untyped})'))

    def test_scoped_differences_bound_exact_sequence_count_and_spare(self):
        first, last, step, index = [f'[ev-var "{x}"]' for x in ("first", "last", "step", "index")]
        boundary = f'[ev-add {first} [ev-var [integer-negation {step}]]]'
        dividend = f'[ev-add [ev-add {last} [ev-var [integer-negation {first}]]] {step}]'
        count = f'[ev-var [integer-tdiv {dividend} {step}]]'
        spare = f'[ev-add [ev-add {count} [ev-var [integer-negation {index}]]] [ev-int "-1"]]'
        for left, right, sign, cut, expected in (
            (last, boundary, '[integer-bound "step" "1" at-least]', "0", "at-least"),
            (boundary, last, '[integer-bound "step" "0" below]', "1", "below"),
        ):
            context = (f'[[integer-expression-relation {index} {count} below] '
                       f'[integer-expression-relation {left} {right} at-least] {sign} '
                       '[ "first" integer] ["last" integer] ["step" integer] ["index" integer]]')
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {dividend} "{cut}" {context})').strip(), expected)
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {count} "0" {context})').strip(), "at-least")
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {spare} "0" {context})').strip(), "at-least")
            wrong = f'[ev-add {spare} [ev-int "-1"]]'
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {wrong} "0" {context})').strip(), "unknown")

    def test_sequence_spare_is_not_inferred_at_or_beyond_count(self):
        count, index = '[ev-var "count"]', '[ev-var "index"]'
        spare = f'[ev-add [ev-add {count} [ev-var [integer-negation {index}]]] [ev-int "-1"]]'
        context = (f'[[integer-expression-relation {index} {count} at-least] '
                   '["index" integer] ["count" integer]]')
        self.assertEqual(
            self.expr(f'(sn.integer-expression-cut {spare} "0" {context})').strip(), "below"
        )

    def test_queue_half_and_remainder_count_bounds(self):
        size, two = '[ev-var "size"]', '[ev-int "2"]'
        half = f'[ev-var [integer-tdiv {size} {two}]]'
        remaining = f'[ev-add {size} [ev-var [integer-negation {half}]]]'
        shifted = f'[ev-add {size} [ev-int "3"]]'
        shifted_half = f'[ev-var [integer-tdiv {shifted} {two}]]'
        shifted_remaining = f'[ev-add {size} [ev-add [ev-var [integer-negation {shifted_half}]] [ev-int "3"]]]'
        for value, lower in ((half, "2"), (remaining, "2"),
                             (shifted_half, "0"), (shifted_remaining, "0")):
            for context, expected in (
                (f'[["size" integer] [integer-bound "size" "{lower}" at-least]]', 'at-least'),
                ('[["size" integer]]', 'unknown'),
            ):
                self.assertEqual(
                    self.expr(f'(sn.integer-expression-cut {value} "1" {context})').strip(),
                    expected,
                )

    def test_sequence_count_folds_to_zero_only_between_adjacent_cuts(self):
        dividend, divisor = '[ev-var "delta"]', '[ev-var "step"]'
        count = f'[ev-var [integer-tdiv {dividend} {divisor}]]'
        cut = f'[integer-expression-relation {count} [ev-int "1"] below]'
        scope = ('["delta" integer] ["step" integer] '
                 '[integer-bound "step" "1" at-least]')
        lower = '[integer-bound "delta" "0" at-least]'
        for refinements, expected in (
            (f'[{cut} {lower} {scope}]', '[ok [ev-int 0]]'),
            (f'[{cut} {scope}]', '[ok [ev-var [integer-tdiv [ev-var delta] [ev-var step]]]]'),
        ):
            actual = self.expr(f'(sn.builtin "div" [{dividend} {divisor}] {refinements})')
            self.assertEqual(actual.strip(), expected)

    def test_sequence_stride_cancellation_preserves_the_exact_index(self):
        first, step, count, index = [f'[ev-var "{x}"]' for x in ("first", "step", "count", "index")]
        prior = f'[ev-add {count} [ev-int "-1"]]'
        spare = f'[ev-add [ev-add {count} [ev-var [integer-negation {index}]]] [ev-int "-1"]]'
        last = f'[ev-add [ev-var [integer-product {step} {prior}]] {first}]'
        value = f'[ev-add {last} [ev-var [integer-negation [ev-var [integer-product {spare} {step}]]]]]'
        scope = '[["first" integer] ["step" integer] ["count" integer] ["index" integer]]'
        for position, expected in ((index, "yes"), (f'[ev-add {index} [ev-int "1"]]', "unknown")):
            target = f'[ev-add {first} [ev-var [integer-product {position} {step}]]]'
            self.assertEqual(self.expr(f'(sr.equal {value} {target} {scope} true)').strip(), expected)

    def test_integer_equality_uses_checked_order_directions(self):
        left, right = '[ev-var "first"]', '[ev-var "last"]'
        types = '["first" integer] ["last" integer]'
        lower = f'[integer-expression-relation {left} {right} at-least]'
        upper = f'[integer-expression-relation {right} {left} at-least]'
        strict = f'[integer-expression-relation {left} {right} below]'
        for scope, expected in ((f'[{lower} {upper} {types}]', "yes"),
                                (f'[{lower} {types}]', "unknown"),
                                (f'[{strict} {types}]', "no")):
            self.assertEqual(self.expr(f'(sr.equal {left} {right} {scope} true)').strip(), expected)

    def test_symbolic_truncating_division_reconstructs_only_matching_operands(self):
        a, b, c = '[ev-var "a"]', '[ev-var "b"]', '[ev-var "c"]'
        positive = '[["a" integer] ["b" integer] ["c" integer] [integer-bound "b" "1" at-least]]'
        negative = '[["a" integer] ["b" integer] [integer-bound "b" "0" below]]'
        unknown = '[["a" integer] ["b" integer]]'
        for context in (positive, negative):
            q = f'[ev-var [integer-tdiv {a} {b}]]'
            r = f'[ev-var [integer-trem {a} {b}]]'
            for op, tag in (("div", "integer-tdiv"), ("rem", "integer-trem")):
                self.assertEqual(self.expr(f'(sn.builtin "{op}" [{a} {b}] {context})').strip(),
                                 f"[ok [ev-var [{tag} [ev-var a] [ev-var b]]]]")
            for product in (f'[ev-var [integer-product {q} {b}]]',
                            f'[ev-var [integer-product {b} {q}]]'):
                for left, right in ((r, product), (product, r)):
                    self.assertEqual(self.expr(f'(sn.builtin "+" [{left} {right}] {context})').strip(),
                                     "[ok [ev-var a]]")
                self.assertEqual(self.expr(f'(sn.builtin "-" [{a} {product}] {context})').strip(),
                                 "[ok [ev-var [integer-trem [ev-var a] [ev-var b]]]]")
            wrong = f'[ev-var [integer-trem {a} {c}]]'
            product = f'[ev-var [integer-product {q} {b}]]'
            self.assertNotEqual(self.expr(f'(sn.builtin "+" [{wrong} {product}] {context})').strip(),
                                "[ok [ev-var a]]")
            wrong_quotient = f'[ev-var [integer-tdiv {c} {b}]]'
            wrong_product = f'[ev-var [integer-product {wrong_quotient} {b}]]'
            self.assertNotEqual(self.expr(f'(sn.builtin "+" [{r} {wrong_product}] {context})').strip(),
                                "[ok [ev-var a]]")
        for op in ("div", "rem"):
            self.assertIn("[blocked", self.expr(f'(sn.builtin "{op}" [{a} {b}] {unknown})'))
            self.assertIn("badarith", self.expr(f'(sn.builtin "{op}" [{a} [ev-int "0"]] {unknown})'))
        q = f'[ev-var [integer-tdiv {a} {b}]]'
        r = f'[ev-var [integer-trem {a} {b}]]'
        product = f'[ev-var [integer-product {q} {b}]]'
        self.assertNotEqual(self.expr(f'(sn.builtin "+" [{r} {product}] {unknown})').strip(),
                            "[ok [ev-var a]]")
        self.assertNotEqual(self.expr(f'(sn.builtin "-" [{a} {product}] {unknown})').strip(),
                            "[ok [ev-var [integer-trem [ev-var a] [ev-var b]]]]")

    def test_symbolic_remainder_bounds_require_matching_checked_context(self):
        a, b, c = '[ev-var "a"]', '[ev-var "b"]', '[ev-var "c"]'
        r = f'[ev-var [integer-trem {a} {b}]]'
        pos = '[["a" integer] ["b" integer] [integer-bound "a" "0" at-least] [integer-bound "b" "1" at-least]]'
        neg = '[["a" integer] ["b" integer] [integer-bound "a" "1" below] [integer-bound "b" "0" below]]'
        unknown = '[["a" integer] ["b" integer]]'
        for ctx, cut, expected, divisor_order in (
            (pos, "0", "at-least", "lt"), (neg, "1", "below", "gt")
        ):
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {r} "{cut}" {ctx})').strip(), expected)
            self.assertEqual(self.expr(f'(sn.refined-integer-order {r} {b} {ctx})').strip(), divisor_order)
            self.assertEqual(self.expr(f'(sn.refined-integer-order {r} {c} {ctx})').strip(), "unknown")
            self.assertEqual(self.expr(f'(sn.refined-integer-order {r} {b} {unknown})').strip(), "unknown")
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {r} "{cut}" {unknown})').strip(), "unknown")

    def test_quotient_view_never_crosses_zero(self):
        x = '[ev-var "x"]'
        four = '[ev-int "4"]'
        context = '[["x" integer] [integer-bound "x" "1" at-least] [integer-bound "x" "2" below]]'
        positive = f'[ev-add {x} [ev-int "4"]]'
        negative = f'[ev-add {x} [ev-int "-4"]]'
        self.assertEqual(self.expr(f'(sn.euclidean-quotient-view {positive} {four} {context})').strip(),
                         "[shift [ev-var x] 4 1]")
        self.assertEqual(self.expr(f'(sn.euclidean-quotient-view {negative} {four} {context})').strip(),
                         "unknown")
        for divisor in ("0", "-4"):
            self.assertEqual(
                self.expr(f'(sn.euclidean-quotient-view {positive} [ev-int "{divisor}"] {context})').strip(),
                "unknown",
            )
        self.assertEqual(self.expr('(sn.divide "5" "4" false)').strip(), "[ok [ev-int 1]]")
        self.assertEqual(self.expr('(sn.divide "-3" "4" false)').strip(), "[ok [ev-int 0]]")
        shifted_q = f'[ev-var [integer-tdiv {positive} {four}]]'
        crossed_q = f'[ev-var [integer-tdiv {negative} {four}]]'
        shifted = f'[ev-var [integer-product [ev-add {shifted_q} [ev-int "-2"]] {four}]]'
        crossed = f'[ev-var [integer-product {crossed_q} {four}]]'
        self.assertNotEqual(self.expr(f'(sr.equal {shifted} {crossed} {context} true)').strip(), "yes")

    def test_symbolic_quotient_sign_requires_both_checked_operand_signs(self):
        a, b = '[ev-var "a"]', '[ev-var "b"]'
        q = f'[ev-var [integer-tdiv {a} {b}]]'
        for a_sign in ("at-least", "below"):
            for b_sign in ("at-least", "below"):
                a_cut = "0" if a_sign == "at-least" else "1"
                b_cut = "1" if b_sign == "at-least" else "0"
                ctx = (f'[["a" integer] ["b" integer] [integer-bound "a" "{a_cut}" {a_sign}] '
                       f'[integer-bound "b" "{b_cut}" {b_sign}]]')
                same = a_sign == b_sign
                cut, expected = ("0", "at-least") if same else ("1", "below")
                self.assertEqual(self.expr(f'(sn.integer-expression-cut {q} "{cut}" {ctx})').strip(), expected)
        unknown = '[["a" integer] ["b" integer] [integer-bound "a" "0" at-least]]'
        self.assertEqual(self.expr(f'(sn.integer-expression-cut {q} "0" {unknown})').strip(), "unknown")

    def test_positive_literal_divisor_cuts(self):
        value = '[ev-var "n"]'
        quotient = f'[ev-var [integer-tdiv {value} [ev-int "60"]]]'
        remainder = f'[ev-var [integer-trem {value} [ev-int "60"]]]'
        context = '[["n" integer] [integer-bound "n" "3600" at-least] [integer-bound "n" "7200" below]]'
        for expression, cut, expected in (
            (quotient, "60", "at-least"), (quotient, "120", "below"),
            (quotient, "61", "unknown"), (remainder, "60", "below"),
            (remainder, "59", "unknown"),
        ):
            self.assertEqual(self.expr(f'(sn.integer-expression-cut {expression} "{cut}" {context})').strip(),
                             expected)
        self.assertEqual(self.expr(f'(sn.integer-expression-cut {quotient} "120" [["n" integer]])').strip(),
                         "unknown")

    def test_radix_normalization_requires_exact_integer_bounds(self):
        q, r = '[ev-var "q"]', '[ev-var "r"]'
        value = f'[ev-add [ev-var [integer-product {q} [ev-int "60"]]] {r}]'
        ctx = '[["q" integer] ["r" integer] [integer-bound "q" "0" at-least] [integer-bound "r" "0" at-least] [integer-bound "r" "60" below]]'
        self.assertEqual(self.expr(f'(sn.numeric "div" [{value} [ev-int "60"]] {ctx})').strip(), "[ok [ev-var q]]")
        self.assertEqual(self.expr(f'(sn.numeric "rem" [{value} [ev-int "60"]] {ctx})').strip(), "[ok [ev-var r]]")
        for bad in (ctx.replace('"60" below', '"61" below'), ctx.replace('"q" "0" at-least', '"q" "-1" at-least')):
            self.assertNotEqual(self.expr(f'(sn.numeric "div" [{value} [ev-int "60"]] {bad})').strip(),
                                "[ok [ev-var q]]")

    def test_low_bit_mask_requires_integer_and_both_sound_range_cuts(self):
        mask = 2**58 - 1
        good = f'[[integer-bound "x" "0" at-least] [integer-bound "x" "{mask + 1}" below] ["x" integer]]'
        for args in (f'[[ev-var "x"] [ev-int "{mask}"]]',
                     f'[[ev-int "{mask}"] [ev-var "x"]]'):
            self.assertEqual(self.expr(f'(sn.builtin "band" {args} {good})').strip(),
                             "[ok [ev-var x]]")
        cases = [
            (mask, f'[[integer-bound "x" "{mask + 1}" below] ["x" integer]]'),
            (mask, '[["x" nonnegative-integer]]'),
            (mask, f'[[integer-bound "x" "0" at-least] [integer-bound "x" "{mask + 1}" below] ["x" bound]]'),
            (mask - 1, good),
            (-1, good),
            (mask, f'[[integer-bound "x" "0" at-least] [integer-bound "x" "{mask + 2}" below] ["x" integer]]'),
        ]
        for candidate, context in cases:
            with self.subTest(mask=candidate, context=context):
                self.assertEqual(self.expr(f'(sn.mask-preserves? "x" "{candidate}" {context})').strip(), "false")

    def test_additive_cancellation_preserves_exact_factor(self):
        a, b, c = '[ev-var "a"]', '[ev-var "b"]', '[ev-var "c"]'
        neg_b = f'[ev-var [integer-negation {b}]]'
        neg_c = f'[ev-var [integer-negation {c}]]'
        ctx = '[["a" integer] ["b" integer] ["c" integer]]'
        for left, right in ((f'[ev-add {a} {neg_b}]', b),
                            (b, f'[ev-add {a} {neg_b}]'),
                            (f'[ev-add {a} {b}]', neg_b),
                            (neg_b, f'[ev-add {a} {b}]')):
            self.assertEqual(self.expr(f'(sn.builtin "+" [{left} {right}] {ctx})').strip(),
                             "[ok [ev-var a]]")
        self.assertNotEqual(self.expr(f'(sn.builtin "+" [[ev-add {a} {b}] {neg_c}] {ctx})').strip(),
                            "[ok [ev-var a]]")

    def test_remainder_split_preserves_exact_operand_identity(self):
        a, b, c = '[ev-var "a"]', '[ev-var "b"]', '[ev-var "c"]'
        r = f'[integer-trem {a} {b}]'
        ctx = (f'[["a" integer] ["b" integer] ["c" integer] [integer-bound "b" "1" at-least] '
               f'[integer-bound "a" "0" at-least] [integer-bound {r} "1" below]]')
        q = f'[ev-var [integer-tdiv {a} {b}]]'
        self.assertEqual(self.expr(f'(sn.builtin "rem" [{a} {b}] {ctx})').strip(), "[ok [ev-int 0]]")
        self.assertEqual(self.expr(f'(sn.builtin "*" [{q} {b}] {ctx})').strip(), "[ok [ev-var a]]")
        self.assertIn("[blocked", self.expr(f'(sn.builtin "rem" [{a} {c}] {ctx})'))
        unresolved = '[["a" integer] ["b" integer] [integer-bound "b" "1" at-least]]'
        self.assertNotEqual(self.expr(f'(sn.builtin "*" [{q} {b}] {unresolved})').strip(),
                            "[ok [ev-var a]]")
        product = f'[ev-var [integer-product [ev-add {q} [ev-int "-1"]] {b}]]'
        remainder = f'[ev-add [ev-var {r}] {b}]'
        self.assertEqual(self.expr(f'(sn.builtin "+" [{product} {remainder}] {unresolved})').strip(),
                         "[ok [ev-var a]]")
        wrong = f'[ev-add [ev-var [integer-trem {a} {c}]] {b}]'
        self.assertNotEqual(self.expr(f'(sn.builtin "+" [{product} {wrong}] {unresolved})').strip(),
                            "[ok [ev-var a]]")

    def test_negated_dividend_and_adjusted_remainder_use_exact_operands(self):
        a, b, c = '[ev-var "a"]', '[ev-var "b"]', '[ev-var "c"]'
        neg_a = f'[ev-var [integer-negation {a}]]'
        r = f'[ev-var [integer-trem {a} {b}]]'
        ctx = ('[["a" integer] ["b" integer] ["c" integer] '
               '[integer-bound "a" "0" below] [integer-bound "b" "1" at-least] '
               f'[integer-bound [integer-trem {a} {b}] "0" below]]')
        for op, tag in (("div", "integer-tdiv"), ("rem", "integer-trem")):
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{neg_a} {b}] {ctx})').strip(),
                f"[ok [ev-var [integer-negation [ev-var [{tag} [ev-var a] [ev-var b]]]]]]")
        adjusted = f'[ev-add {r} {b}]'
        self.assertEqual(self.expr(f'(sn.integer-expression-cut {adjusted} "1" {ctx})').strip(), "at-least")
        self.assertEqual(self.expr(f'(sn.refined-integer-order {adjusted} {b} {ctx})').strip(), "lt")
        self.assertEqual(self.expr(f'(sn.refined-integer-order {adjusted} {c} {ctx})').strip(), "unknown")
        unknown = '[["a" integer] ["b" integer]]'
        self.assertEqual(self.expr(f'(sn.integer-expression-cut {adjusted} "1" {unknown})').strip(), "unknown")

    def test_arbitrary_precision_arithmetic_against_python_oracle(self):
        rng = random.Random(0x1A2B3C)
        cases = [(0, 1), (1, -1), (-(2**200), 2**199)]
        for _ in range(10):
            a = rng.randrange(-(2**200), 2**200)
            b = rng.randrange(-(2**200), 2**200) or 1
            cases.append((a, b))
        for a, b in cases:
            with self.subTest(op="+", a=a, b=b):
                self.assert_int_result("+", (a, b), a + b)
            with self.subTest(op="-", a=a, b=b):
                self.assert_int_result("-", (a, b), a - b)
            with self.subTest(op="*", a=a, b=b):
                self.assert_int_result("*", (a, b), a * b)
            q = abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1)
            with self.subTest(op="div", a=a, b=b):
                self.assert_int_result("div", (a, b), q)
            with self.subTest(op="rem", a=a, b=b):
                self.assert_int_result("rem", (a, b), a - q * b)
            for op, expected in (("<", a < b), ("=<", a <= b),
                                 (">", a > b), (">=", a >= b)):
                with self.subTest(op=op, a=a, b=b):
                    self.assert_bool_result(op, (a, b), expected)

    def test_vectors_from_lean_erlang_runtime(self):
        # Mirrors addition_numeric_types, multiplication_numeric_types,
        # remainder_signs_and_zero, and div/2_signs in the Lean runtime tests.
        self.assert_int_result("+", (2, 3), 5)
        self.assert_int_result("*", (-7, 2**100), -7 * 2**100)
        for a, b in ((7, -3), (-7, 3), (-7, -3)):
            q = abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1)
            self.assert_int_result("div", (a, b), q)
        for a, b, expected in ((7, 3, 1), (-7, 3, -1),
                               (7, -3, 1), (-7, -3, -1)):
            self.assert_int_result("rem", (a, b), expected)

    def test_unary_and_zero_boundary_cases(self):
        for value in (0, 1, -1, 2**200, -(2**200)):
            self.assert_int_result("-", (value,), -value)
            self.assert_int_result("abs", (value,), abs(value))
        for a in (-29, -1, 0, 1, 29):
            self.assert_int_result("+", (a, 0), a)
        plus = self.expr('(sn.builtin "+" [[ev-var "x"]] [["x" integer]])')
        self.assertIn('[ok [ev-var x]]', plus, plus)
        for op in ("div", "rem"):
            output = self.call(op, "23", "0")
            self.assertIn('[error error [ev-atom badarith]]', output, output)
            output = self.call(op, "-23", "-0")
            self.assertIn('[error error [ev-atom badarith]]', output, output)
        self.assert_int_result("*", (99, 99), 9801)
        self.assertIn('[ok [ev-int 0]]', self.expr('(sn.builtin "-" [[ev-int "-0"]] [])'))
        nested_negative = self.expr('(sn.builtin "-" [[ev-int "-3"]] [])')
        self.assertIn('[ok [ev-int 3]]', nested_negative, nested_negative)

    def test_integer_comparisons_and_symbolic_add_normalization(self):
        checks = [("<", 2, 3, True), ("<", 3, 3, False), ("=<", 3, 3, True),
                  (">", 4, -2, True), (">=", 4, 4, True), (">=", 2, 4, False)]
        for op, a, b, expected in checks:
            output = self.call(op, str(a), str(b))
            atom = "true" if expected else "false"
            self.assertIn(f'[ev-atom {atom}]', output, output)

        normalized = self.expr('(sn.builtin "+" [[ev-var "x"] [ev-var "y"]] [["x" integer] ["y" integer]])')
        self.assertIn('[ok [ev-add [ev-var x] [ev-var y]]]', normalized, normalized)
        blocked = self.expr('(sn.builtin "+" [[ev-var "x"] [ev-int "1"]] [])')
        self.assertIn('[blocked addition requires a known integer case]', blocked, blocked)
        for args in ('[[ev-int "1"] [ev-atom "a"]]',
                     '[[ev-atom "a"] [ev-atom "b"]]'):
            output = self.expr(f'(sn.builtin "<" {args} [])')
            self.assertIn('[ok [ev-atom true]]', output, output)
        unknown = self.expr('(sn.builtin "<" [[ev-var "x"] [ev-atom "a"]] [])')
        self.assertIn('[blocked term comparison requires the complete term order]', unknown, unknown)

    def test_symbolic_signed_shift_and_radix_mask(self):
        i, s = '[ev-var "i"]', '[ev-var "s"]'
        ctx = '[["i" integer] ["s" integer] [integer-bound "s" "0" at-least]]'
        shift = f'[ev-var [integer-bsr {i} {s}]]'
        digit = f'[ev-var [integer-band15 {shift}]]'
        self.assertEqual(self.expr(f'(sn.builtin "bsr" [{i} {s}] {ctx})').strip(),
                         '[ok [ev-var [integer-bsr [ev-var i] [ev-var s]]]]')
        self.assertEqual(self.expr(f'(sn.builtin "band" [{shift} [ev-int "15"]] {ctx})').strip(),
                         '[ok [ev-var [integer-band15 [ev-var [integer-bsr [ev-var i] [ev-var s]]]]]]')
        for op, bound, expected in ((">=", "0", "true"), ("<", "16", "true"),
                                    ("<", "0", "false"), (">=", "16", "false")):
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{digit} [ev-int "{bound}"]] {ctx})').strip(),
                             f'[ok [ev-atom {expected}]]')
        self.assertIn('[blocked', self.expr(f'(sn.builtin "<" [{digit} [ev-int "15"]] {ctx})'))
        self.assertIn('[blocked', self.expr(f'(sn.builtin "bsr" [{i} {s}] [["i" integer]])'))
        self.assertIn('[blocked', self.expr(f'(sn.builtin "bsr" [{i} {s}] [["i" integer] ["s" integer]])'))
        self.assertIn('[blocked', self.expr(f'(sn.builtin "bsr" [{i} [ev-int "-1"]] [["i" integer]])'))
        self.assertIn('[blocked', self.expr(
            f'(sn.builtin "bsr" [{i} {s}] [["i" integer] ["s" integer] [integer-bound "s" "0" below]])'))
        self.assertIn('[blocked', self.expr(f'(sn.builtin "band" [{i} [ev-int "15"]] [])'))
        for value, count in ((-17, 2), (-17, -2), (17, 2), (17, -2)):
            expected = value >> count if count >= 0 else value << -count
            self.assert_int_result("bsr", (value, count), expected)
            self.assert_int_result("band", (expected, 15), expected & 15)

    def test_shifted_induction_boundary(self):
        value = '[ev-add [ev-var "n"] [ev-int "-4"]]'
        ctx = '[["n" integer] ["n" positive-integer] [integer-bound "n" "4" below]]'
        self.assertEqual(self.expr(f'(sn.builtin ">" [{value} [ev-int "0"]] {ctx})').strip(),
                         '[ok [ev-atom false]]')
        large_ctx = '[["n" integer] ["n" positive-integer] [integer-bound "n" "4" at-least]]'
        self.assertEqual(
            self.expr(f'(sj.induction-hypothesis? "n" "-4" '
                      f'[returns "m" "f" [{value}] [ev-atom "true"]] {large_ctx} '
                      f'[[induction-hypothesis "n" "s" [returns "m" "f" [[ev-var "s"]] [ev-atom "true"]]]])').strip(),
            'true')

    def test_radix_tuple_update_stays_exact_and_does_not_guess(self):
        digit = '[ev-var [integer-band15 [ev-var "x"]]]'
        slot = f'[ev-add {digit} [ev-int "1"]]'
        items = ' '.join(['[ev-atom "old"]'] * 16 + ['[ev-atom "last"]'])
        update = f'[ev-var [radix-tuple-update {slot} [{items}] [ev-atom "new"]]]'
        self.assertEqual(self.expr(f'(sr.constructor-mismatch nil {update} [])').strip(), 'no')
        self.assertEqual(self.expr(f'(sr.constructor-mismatch cons {update} [])').strip(), 'no')
        self.assertEqual(self.expr(f'(sr.constructor-mismatch tuple {update} [])').strip(), 'unknown')
        self.assertEqual(self.expr('(sr.constructor-mismatch nil [ev-var "untyped"] [])').strip(), 'unknown')
        self.assertEqual(
            self.expr(f'(st.builtin "Erlang.erlang" "element" [{slot} {update}] [])').strip(),
            '[ok [ev-atom new]]')
        self.assertEqual(
            self.expr(f'(st.builtin "Erlang.erlang" "element" [[ev-int "17"] {update}] [])').strip(),
            '[ok [ev-atom last]]')
        self.assertIn('[blocked', self.expr(
            f'(st.builtin "Erlang.erlang" "element" [[ev-int "1"] {update}] [])'))
        short = ' '.join(['[ev-atom "old"]'] * 15)
        self.assertIn('[blocked', self.expr(
            f'(st.builtin "Erlang.erlang" "setelement" [{slot} [ev-tuple [{short}]] [ev-atom "new"]] [])'))

    def test_explicit_integer_product_step(self):
        x, n = '[ev-var "x"]', '[ev-var "n"]'
        context = '[["x" integer] ["n" integer]]'
        for swapped in (False, True):
            product = (f'[ev-var [integer-product {n} {x}]]' if swapped else
                       f'[ev-var [integer-product {x} {n}]]')
            for op, offset in (("+", "1"), ("-", "-1")):
                count = f'[ev-add [ev-var n] [ev-int {offset}]]'
                result = (f'[ev-var [integer-product {count} [ev-var x]]]' if swapped else
                          f'[ev-var [integer-product [ev-var x] {count}]]')
                orders = ((product, x), (x, product)) if op == "+" else ((product, x),)
                for left, right in orders:
                    with self.subTest(swapped=swapped, op=op, left=left):
                        self.assertEqual(self.expr(f'(sn.builtin "{op}" [{left} {right}] {context})').strip(),
                                         f'[ok {result}]')

        # Adjusting a literal count also goes through multiplication's unit rules.
        for count, op, expected in (("0", "+", "[ev-var x]"),
                                    ("1", "-", "[ev-int 0]"),
                                    ("2", "-", "[ev-var x]"),
                                    ("-2", "+", "[ev-var [integer-negation [ev-var x]]]")):
            product = f'[ev-var [integer-product {x} [ev-int "{count}"]]]'
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{product} {x}] {context})').strip(),
                             f'[ok {expected}]')

        for offset, op in (("-1", "+"), ("1", "-")):
            count = f'[ev-add {n} [ev-int "{offset}"]]'
            product = f'[ev-var [integer-product {x} {count}]]'
            self.assertEqual(self.expr(f'(sn.builtin "{op}" [{product} {x}] {context})').strip(),
                             '[ok [ev-var [integer-product [ev-var x] [ev-var n]]]]')

        opaque = '[ev-var "p"]'
        self.assertEqual(self.expr(f'(sn.builtin "+" [{opaque} {x}] [["p" integer] ["x" integer]])').strip(),
                         '[ok [ev-add [ev-var p] [ev-var x]]]')
        self.assertIn('[blocked', self.expr(f'(sn.builtin "+" [{x} [ev-var [integer-product {x} {n}]]] [])'))
        product = f'[ev-var [integer-product {x} {n}]]'
        self.assertEqual(self.expr(f'(sn.builtin "+" [{product} [ev-var "y"]] '
                                   '[["x" integer] ["n" integer] ["y" integer]])').strip(),
                         '[ok [ev-add [ev-var [integer-product [ev-var x] [ev-var n]]] [ev-var y]]]')
        self.assert_int_result("+", (3, 4), 7)
        self.assert_int_result("-", (3, 4), -1)
        for unit in ("0", "1", "-1"):
            actual = self.expr(f'(sn.builtin "*" [{x} [ev-int "{unit}"]] {context})')
            expected = {"0": "[ev-int 0]", "1": "[ev-var x]",
                        "-1": "[ev-var [integer-negation [ev-var x]]]"}[unit]
            self.assertEqual(actual.strip(), f'[ok {expected}]')

    def test_bitwise_complement_matches_unbounded_signed_integer_semantics(self):
        rng = random.Random(0xB17)
        values = [0, 1, -1, 2**200, -(2**200), 2**257 + 17, -(2**257 + 17)]
        values.extend(rng.randrange(-(2**200), 2**200) for _ in range(8))
        for value in values:
            with self.subTest(value=value):
                self.assert_int_result("bnot", (value,), ~value)

        noninteger = self.expr('(sn.builtin "bnot" [[ev-atom "x"]] [])')
        self.assertIn('[error error [ev-atom badarith]]', noninteger, noninteger)
        symbolic = self.expr('(sn.builtin "bnot" [[ev-var "x"]] [])')
        self.assertIn('[blocked integer operation requires concrete integers]', symbolic, symbolic)

    def test_binary_bitwise_operations_match_unbounded_signed_integer_semantics(self):
        rng = random.Random(0xB17B17)
        cases = [(0, 0), (-1, 0), (-1, -1), (7, -3), (-7, 3),
                 (2**257 + 37, -(2**223 + 11)),
                 (-(2**300 + 99), -(2**199 + 3))]
        cases.extend((rng.randrange(-(2**240), 2**240),
                      rng.randrange(-(2**240), 2**240)) for _ in range(12))
        for a, b in cases:
            for op, oracle in (("band", lambda: a & b),
                               ("bor", lambda: a | b),
                               ("bxor", lambda: a ^ b)):
                with self.subTest(op=op, a=a, b=b):
                    self.assert_int_result(op, (a, b), oracle())

        noninteger = self.expr('(sn.builtin "band" [[ev-int "3"] [ev-nil]] [])')
        self.assertIn('[error error [ev-atom badarith]]', noninteger, noninteger)
        symbolic = self.expr('(sn.builtin "bxor" [[ev-var "x"] [ev-int "7"]] [])')
        self.assertIn('[blocked integer operation requires concrete integers]', symbolic, symbolic)

    def test_shifts_match_signed_arithmetic_and_bound_large_counts(self):
        huge_count = 10**100
        cases = [(0, 0), (1, 1), (-1, 1), (7, 3), (-7, 3),
                 (2**180 + 73, 61), (-(2**220 + 9), 137),
                 (3, -4), (-3, -4), (3, -80), (-3, -80)]
        for value, count in cases:
            with self.subTest(value=value, count=count):
                self.assert_int_result("bsl", (value, count), value << count if count >= 0 else value >> -count)
                self.assert_int_result("bsr", (value, count), value >> count if count >= 0 else value << -count)
        for value in (0, 1, -1, 2**200 + 1, -(2**200 + 1)):
            self.assert_int_result("bsr", (value, huge_count), value >> huge_count)
            self.assert_int_result("bsl", (value, -huge_count), value >> huge_count)
        self.assert_int_result("bsl", (0, huge_count), 0)

        over_budget = self.expr('(sn.builtin "bsl" [[ev-int "1"] [ev-int "4097"]] [])')
        self.assertIn('[blocked left shift exceeds the Shen resource budget]', over_budget, over_budget)
        reversed_over_budget = self.expr('(sn.builtin "bsr" [[ev-int "1"] [ev-int "-4097"]] [])')
        self.assertIn('[blocked left shift exceeds the Shen resource budget]', reversed_over_budget, reversed_over_budget)
        for op in ("bsl", "bsr"):
            invalid = self.expr(f'(sn.builtin "{op}" [[ev-atom "x"] [ev-int "1"]] [])')
            self.assertIn('[error error [ev-atom badarith]]', invalid, invalid)
            invalid_count = self.expr(f'(sn.builtin "{op}" [[ev-int "1"] [ev-atom "x"]] [])')
            self.assertIn('[error error [ev-atom badarith]]', invalid_count, invalid_count)
        symbolic = self.expr('(sn.builtin "bsr" [[ev-int "3"] [ev-var "n"]] [])')
        self.assertIn('[blocked integer operation requires concrete integers]', symbolic, symbolic)

    def test_finite_numeric_order_matches_exact_python_integer_float_comparison(self):
        rng = random.Random(0xB164)
        cases = [(0, 1 << 63), (0, 1), (0, (1 << 63) | 1), (2**53 + 1, 1076 << 52),
                 (2**1024, (2046 << 52) | ((1 << 52) - 1))]
        cases += [(rng.randrange(-2**80, 2**80), rng.getrandbits(64)) for _ in range(24)]
        comparisons, expected = [], []
        for integer, bits in cases:
            exponent = (bits >> 52) & 2047
            if exponent == 2047:
                continue
            value = struct.unpack(">d", bits.to_bytes(8, "big"))[0]
            sign = "jtrue" if bits >> 63 else "jfalse"
            fraction = bits & ((1 << 52) - 1)
            comparisons.append(
                f'(sn.compare-number [ev-int "{integer}"] [ev-float {sign} "{exponent}" "{fraction}"])'
            )
            expected.append("lt" if integer < value else "gt" if integer > value else "eq")
        for start in range(0, len(comparisons), 15):
            stop = start + 15
            self.assertEqual(self.expr("[" + " ".join(comparisons[start:stop]) + "]").strip(),
                             "[" + " ".join(expected[start:stop]) + "]")

    def test_binary64_rounding_handles_ties_and_subnormals(self):
        from fractions import Fraction
        from math import ceil, floor, trunc

        values = (0.0, -0.0, 0.5, -0.5, 2.5, -2.5, 1.75, -1.75, 2.0**100,
                  float.fromhex("0x0.0000000000001p-1022"),
                  -float.fromhex("0x0.0000000000001p-1022"))
        for value in values:
            bits = int.from_bytes(struct.pack(">d", value), "big")
            sign = "jtrue" if bits >> 63 else "jfalse"
            term = f'[ev-float {sign} "{(bits >> 52) & 2047}" "{bits & ((1 << 52) - 1)}"]'
            half_away = floor(abs(Fraction(value)) + Fraction(1, 2))
            expected = (floor(value), ceil(value), trunc(value), -half_away if value < 0 else half_away)
            operators = ("floor", "ceil", "trunc", "round")
            expression = "[" + " ".join(f'(sn.builtin "{op}" [{term}] [])' for op in operators) + "]"
            with self.subTest(value=value):
                self.assertEqual(self.expr(expression).strip(),
                                 "[" + " ".join(f"[ok [ev-int {n}]]" for n in expected) + "]")

    def test_integer_to_binary64_rounds_ties_even_and_rejects_overflow(self):
        max_finite = (2**53 - 1) << 971
        overflow_tie = max_finite + 2**970
        cases = (0, -1, 2**52 + 1, 2**53 + 1, 2**53 + 3, -(2**53 + 3), 2**54 - 1,
                 2**100 + 2**47 + 1, max_finite, overflow_tie - 1, overflow_tie, 2**1024)
        for integer in cases:
            try:
                bits = int.from_bytes(struct.pack(">d", float(integer)), "big")
            except OverflowError:
                expected = "[error error [ev-atom badarg]]"
            else:
                sign = "jtrue" if bits >> 63 else "jfalse"
                expected = f"[ok [ev-float {sign} {(bits >> 52) & 2047} {bits & ((1 << 52) - 1)}]]"
            with self.subTest(integer=integer):
                self.assertEqual(self.call("float", str(integer)).strip(), expected)

    def test_binary64_arithmetic_rounds_exact_results(self):
        import math
        import operator

        def term(value):
            if isinstance(value, int):
                return f'[ev-int "{value}"]'
            bits = int.from_bytes(struct.pack(">d", value), "big")
            sign = "jtrue" if bits >> 63 else "jfalse"
            return f'[ev-float {sign} "{(bits >> 52) & 2047}" "{bits & ((1 << 52) - 1)}"]'

        tiny = float.fromhex("0x0.0000000000001p-1022")
        largest = float.fromhex("0x1.fffffffffffffp+1023")
        cases = (
            ("+", operator.add, 1.0, 2.0**-53),
            ("+", operator.add, 1.0, 3 * 2.0**-53),
            ("+", operator.add, largest, tiny),
            ("+", operator.add, largest, largest),
            ("+", operator.add, -0.0, -0.0),
            ("+", operator.add, 2**53 + 1, -float(2**53)),
            ("-", operator.sub, -0.0, 0.0),
            ("-", operator.sub, 2.0**-1022, tiny),
            ("-", operator.sub, tiny, tiny),
            ("*", operator.mul, -0.0, 3),
            ("*", operator.mul, tiny, -0.5),
            ("*", operator.mul, tiny, 1.5),
            ("*", operator.mul, largest, 2.0),
            ("/", operator.truediv, 1, 3),
            ("/", operator.truediv, 1.0, -0.0),
            ("/", operator.truediv, 0.0, 0.0),
            ("/", operator.truediv, 0.0, -3.0),
            ("/", operator.truediv, largest, 0.5),
            ("/", operator.truediv, tiny, 2.0),
            ("/", operator.truediv, tiny * 3, 2.0),
            ("/", operator.truediv, 2.0**-1022 - tiny, 1.0 - 2.0**-52),
        )
        for op, evaluate, left, right in cases:
            try:
                result = evaluate(float(left), float(right))
            except ZeroDivisionError:
                result = math.inf
            encoded = term(result).replace('"', "") if math.isfinite(result) else None
            expected = f"[ok {encoded}]" if encoded else "[error error [ev-atom badarith]]"
            with self.subTest(op=op, left=left, right=right):
                actual = self.expr(f'(sr.builtin "{op}" [{term(left)} {term(right)}] [])')
                self.assertEqual(actual.strip(), expected)

    def test_float_sign_operations_preserve_the_binary64_zero_encoding(self):
        expression = ('[(sn.builtin "+" [[ev-float jtrue "0" "0"]] []) '
                      '(sn.builtin "-" [[ev-float jtrue "0" "0"]] []) '
                      '(sn.builtin "abs" [[ev-float jtrue "0" "0"]] [])]')
        self.assertEqual(self.expr(expression).strip(),
                         "[[ok [ev-float jtrue 0 0]] [ok [ev-float jfalse 0 0]] "
                         "[ok [ev-float jfalse 0 0]]]")

    def test_integer_min_max_and_rounding_preserve_arbitrary_precision(self):
        low, high = -(2**200), 2**200
        self.assert_int_result("min", (high, low), low)
        self.assert_int_result("max", (low, high), high)
        for op in ("floor", "ceil", "round", "trunc"):
            self.assert_int_result(op, (low,), low)
        out = self.expr('(sn.builtin "min" [[ev-var "x"] [ev-int "1"]] [])')
        self.assertIn("[blocked min or max requires the complete term order]", out)

    def test_rounding_and_abs_raise_badarg_for_concrete_nonnumeric_values(self):
        for op in ("abs", "floor", "ceil", "round", "trunc"):
            with self.subTest(op=op):
                out = self.expr(f'(sn.builtin "{op}" [[ev-atom "x"]] [])')
                self.assertIn("[error error [ev-atom badarg]]", out)
                symbolic = self.expr(f'(sn.builtin "{op}" [[ev-var "x"]] [])')
                self.assertIn("[blocked rounding requires a known numeric case]", symbolic)

    def test_concrete_nonintegers_are_badarith_unknowns_block(self):
        for value in ('[ev-atom "x"]', '[ev-nil]', '[ev-cons [ev-int "1"] [ev-nil]]',
                      '[ev-tuple []]', '[ev-map []]'):
            for args in (f'[{value} [ev-int "1"]]', f'[[ev-int "1"] {value}]'):
                with self.subTest(args=args):
                    output = self.expr(f'(sn.builtin "+" {args} [])')
                    self.assertIn('[error error [ev-atom badarith]]', output, output)


if __name__ == "__main__":
    unittest.main()
