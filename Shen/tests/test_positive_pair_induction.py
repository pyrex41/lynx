"""Adversarial checks for positive-pair induction and integer trichotomy."""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST")
class PositivePairInductionTests(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_only_strict_positive_subtractions_are_induction_instances(self):
        body = '[returns "M" "f" [[ev-var "a"] [ev-var "b"]] [ev-int "1"]]'
        context = f'[[positive-pair-hypothesis "x" "y" "a" "b" {body}]]'
        refs = ('[[integer-relation "x" "y" below] '
                '[integer-bound "x" "1" at-least] ["x" integer] '
                '[integer-bound "y" "1" at-least] ["y" integer]]')
        x, y = '[ev-var "x"]', '[ev-var "y"]'
        diff = f'[ev-add {y} [ev-var [integer-negation {x}]]]'
        goal = body.replace('[ev-var "a"]', x).replace('[ev-var "b"]', diff)
        proof = f'[use-positive-pair-induction {x} {diff}]'
        self.check(f'(sj.check-context [] [] {refs} {context} {goal} {proof})', "true")
        self.check(f'(sj.check-context [] [] {refs} [] {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] {refs} {context} {goal} '
                   f'[use-positive-pair-induction {x} {y}])', "false")
        self.check(f'(sj.check-context [] [] '
                   f'[[integer-bound "x" "1" at-least] ["x" integer] '
                   f'[integer-bound "y" "1" at-least] ["y" integer]] '
                   f'{context} {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] '
                   f'[[integer-relation "x" "y" below] ["x" integer] '
                   f'[integer-bound "y" "1" at-least] ["y" integer]] '
                   f'{context} {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [] '
                   f'[[integer-relation "x" "y" below] [integer-bound "x" "1" at-least] '
                   f'[integer-bound "y" "1" at-least] ["y" integer]] '
                   f'{context} {goal} {proof})', "false")

    def test_rule_is_scoped_and_capture_free(self):
        pa = '[returns "Erlang.erlang" ">" [[ev-var "a"] [ev-int "0"]] [ev-atom "true"]]'
        pb = '[returns "Erlang.erlang" ">" [[ev-var "b"] [ev-int "0"]] [ev-atom "true"]]'
        fact = '[returns "M" "f" [] [ev-int "1"]]'
        body = f'[implies {fact} {fact}]'
        goal = f'[forall-integer "a" [forall-integer "b" [implies {pa} [implies {pb} {body}]]]]'
        self.check(f'(sj.check [] [] {goal} '
                   '[induct-positive-pair "x" "y" [intro [hypothesis]]])', "true")
        self.check(f'(sj.check [] [] {goal} '
                   '[induct-positive-pair "b" "y" [intro [hypothesis]]])', "false")
        self.check(f'(sj.check [] [] {goal} '
                   '[induct-positive-pair "x" "x" [intro [hypothesis]]])', "false")

    def test_substitution_respects_both_motive_binders(self):
        body = '[returns "M" "f" [[ev-var "a"] [ev-var "b"] [ev-var "outer"]] [ev-int "1"]]'
        hypothesis = f'[positive-pair-hypothesis "x" "y" "a" "b" {body}]'
        for binder in ("a", "b"):
            self.check(
                f'(= (sj.substitute "{binder}" [ev-nil] {hypothesis}) {hypothesis})',
                "true",
            )
            self.check(
                f'(sj.capture-free? "outer" [ev-var "{binder}"] {hypothesis})',
                "false",
            )
        substituted = hypothesis.replace('[ev-var "outer"]', '[ev-nil]')
        self.check(f'(= (sj.substitute "outer" [ev-nil] {hypothesis}) {substituted})', "true")

    def test_trichotomy_checks_all_three_and_needs_integer_types(self):
        goal = '[returns "Erlang.erlang" "is_atom" [[ev-atom "ok"]] [ev-atom "true"]]'
        proof = '[cases-integer-order "x" "y" [evaluate] [evaluate] [evaluate]]'
        refs = '[["x" integer] ["y" integer]]'
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {proof})', "true")
        self.check(f'(sj.check-context [] [validated-calls] [["x" integer]] [] {goal} {proof})', "false")
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} '
                   '[cases-integer-order "x" "y" [evaluate] [hypothesis] [evaluate]])', "false")

    def test_typed_relational_equality_and_order(self):
        x, y = '[ev-var "x"]', '[ev-var "y"]'
        for relation, equality, reverse in [
            ('[integer-relation "x" "y" below]', "no", "above"),
            ('[integer-relation "x" "y" equal]', "yes", "equal"),
        ]:
            refs = f'[{relation} ["x" integer] ["y" integer]]'
            self.check(f'(sr.equal {x} {y} {refs} true)', equality)
            self.check(f'(sn.integer-relation "y" "x" {refs})', reverse)
            self.check(f'(sr.equal {x} {y} [{relation}] true)', "unknown")
