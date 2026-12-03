"""Soundness boundaries for the multiplication certificate's shared rules."""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST")
class MultiplicationCalculusTests(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_negated_nonpositive_witness(self):
        value = '[ev-var [integer-negation [ev-var "b"]]]'
        for bound, expected in [("1", "true"), ("2", "false")]:
            self.check(f'(sj.nonnegative-integer-witness? {value} '
                       f'[[integer-bound "b" "{bound}" below] ["b" integer]])', expected)
        self.check(f'(sj.nonnegative-integer-witness? {value} '
                   '[[integer-bound "b" "1" below]])', "false")

    def test_structured_values_require_typed_scoped_operands(self):
        product = '[ev-var [integer-product [ev-var "a"] [ev-var [integer-negation [ev-var "b"]]]]]'
        self.check(f'(sj.valid-proposition-value? {product} ["a" "b"] ["a" "b"])', "true")
        self.check(f'(sj.valid-proposition-value? {product} ["a" "b"] ["a"])', "false")
        self.check(f'(sj.valid-proposition-value? {product} ["a"] ["a" "b"])', "false")

    def test_inequality_cases_require_scope_and_check_both_branches(self):
        goal = '[returns "Erlang.erlang" "is_atom" [[ev-atom "ok"]] [ev-atom "true"]]'
        left, right = '[ev-var "a"]', '[ev-var "b"]'
        refs = '[["a" integer] ["b" integer]]'
        proof = f'[cases-erlang-inequality {left} {right} [evaluate] [evaluate]]'
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {proof})', "true")
        self.check(f'(sj.check-context [] [validated-calls] [["a" integer]] [] {goal} {proof})', "false")
        broken = f'[cases-erlang-inequality {left} {right} [evaluate] [hypothesis]]'
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {broken})', "false")
