"""Adversarial checks for exact integer quotient-witness rules."""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST")
class Gcd02ArithmeticTests(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_factor_sum_requires_both_exact_equations_and_typed_operands(self):
        v = lambda x: f'[ev-var "{x}"]'
        mul = lambda a, b: f'[ev-mul {a} {b}]'
        eq = lambda a, b: f'[returns "Erlang.erlang" "=:=" [{a} {b}] [ev-atom "true"]]'
        d, q, r, k, target = map(v, ("d", "q", "r", "k", "target"))
        first = eq(k, mul(d, q))
        diff = f'[ev-add {target} [ev-var [integer-negation {k}]]]'
        second = eq(diff, mul(d, r))
        goal = eq(target, mul(d, f'[ev-add {q} {r}]'))
        refs = '[["d" integer] ["q" integer] ["r" integer] ["k" integer] ["target" integer]]'
        context = f'[{first} {second}]'
        proof = f'[factor-sum {k} [hypothesis] [hypothesis]]'
        self.check(f'(sj.check-context [] [] {refs} {context} {goal} {proof})', "true")
        self.check(f'(sj.check-context [] [] {refs} [{first}] {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] {refs} [{second}] {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] '
                   f'[["d" integer] ["q" integer] ["k" integer] ["target" integer]] '
                   f'{context} {goal} {proof})', "false")
        wrong = eq(target, mul(d, f'[ev-add {r} {q}]'))
        self.check(f'(sj.check-context [] [] {refs} {context} {wrong} {proof})', "false")

    def test_rewrite_needs_exact_integer_equality_and_capture_free_replacement(self):
        x, d, q = '[ev-var "x"]', '[ev-var "d"]', '[ev-var "q"]'
        value = f'[ev-mul {d} {q}]'
        equality = f'[returns "Erlang.erlang" "=:=" [{x} {value}] [ev-atom "true"]]'
        goal = f'[returns "M" "f" [{x}] [ev-int "1"]]'
        rewritten = f'[returns "M" "f" [{value}] [ev-int "1"]]'
        refs = '[["x" integer] ["d" integer] ["q" integer]]'
        proof = f'[rewrite-integer "x" {value} [hypothesis] [hypothesis]]'
        self.check(f'(sj.check-context [] [] {refs} [{equality} {rewritten}] {goal} {proof})', "true")
        self.check(f'(sj.check-context [] [] {refs} [{rewritten}] {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] [["x" integer] ["d" integer]] '
                   f'[{equality} {rewritten}] {goal} {proof})', "false")
        recursive = f'[ev-add {x} [ev-int "1"]]'
        self.check(f'(sj.check-context [] [] {refs} [] {goal} '
                   f'[rewrite-integer "x" {recursive} [hypothesis] [hypothesis]])', "false")

    def test_factor_product_bound_needs_exact_types_and_signs(self):
        d, q = '[ev-var "d"]', '[ev-var "q"]'
        product = f'[ev-var [integer-product {d} {q}]]'
        refs = '[[integer-bound "d" "0" at-least] [integer-bound "q" "1" at-least] ["d" integer] ["q" integer]]'
        result = '[ok [ev-atom "false"]]'
        self.check(f'(= (sn.numeric ">" [{d} {product}] {refs}) {result})', "true")
        self.check(f'(= (sn.numeric ">" [{d} {product}] '
                   f'[[integer-bound "d" "0" at-least] [integer-bound "q" "0" at-least] '
                   f'["d" integer] ["q" integer]]) {result})', "false")
        self.check(f'(sn.factor-product-lower? {d} {q} '
                   f'[[integer-bound "d" "0" at-least] [integer-bound "q" "1" at-least] '
                   f'["d" integer]])', "false")
        fake = '[ev-var [integer-product [ev-var "missing"] [ev-var "also-missing"]]]'
        self.check(f'(sn.exact-integer? {fake} {refs})', "false")
