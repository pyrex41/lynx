"""Checks for nonpositive quantification and scoped negative induction."""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class NegativeInductionTests(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_integer_vacuity_requires_a_distinct_successful_return(self):
        for dividend, claimed, expected in (("3", "0", "true"), ("3", "1", "false"),
                                            ("2", "1", "true"), ("z", "1", "false")):
            value = '[ev-var "z"]' if dividend == "z" else f'[ev-int "{dividend}"]'
            premise = f'[returns "Erlang.erlang" "rem" [{value} [ev-int "2"]] [ev-int "{claimed}"]]'
            result = '[returns "Erlang.erlang" "is_integer" [[ev-int "0"]] [ev-atom "false"]]'
            self.check(f'(sj.check-context [] [validated-calls] [["z" integer]] [] '
                       f'[implies {premise} {result}] [vacuous])', expected)

    def test_nonpositive_witnesses_and_bounds(self):
        for value, expected in [('"0"', "true"), ('"-2"', "true"),
                                ('"1"', "false"), ('"-0"', "false")]:
            self.check(f'(sj.nonpositive-integer-witness? [ev-int {value}] [])', expected)
        for bound, amount, expected in [("0", "1", "true"), ("0", "2", "false"),
                                        ("-1", "2", "true"), ("0", "0", "false"),
                                        ("0", "-1", "false")]:
            self.check(f'(sj.nonpositive-integer-witness? [ev-add [ev-var "x"] [ev-int "{amount}"]] '
                       f'[[integer-bound "x" "{bound}" below] ["x" integer]])', expected)

    def test_introduction_elimination_and_batch(self):
        atom = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        prop = f'[forall-nonpositive-integer "n" [implies {atom} {atom}]]'
        intro = '[forall-nonpositive-integer-intro "x" [intro [hypothesis]]]'
        self.check(f'(sj.check [] [] {prop} {intro})', "true")
        self.check(f'(sj.valid-proposition? [] {prop} [])', "true")
        self.check(f'(sj.check [] [] {prop} [forall-nonpositive-integer-intro "n" [intro [hypothesis]]])', "false")
        instantiated = atom.replace('[ev-var "n"]', '[ev-int "-1"]')
        goal = f'[implies {instantiated} {instantiated}]'
        self.check(f'(sj.check [] [] {goal} [forall-nonpositive-integer-elim {prop} [ev-int "-1"] {intro}])', "true")
        self.check(f'(sj.check [] [] {goal} [forall-elim-many {prop} [[ev-int "-1"]] {intro}])', "true")
        self.check(f'(sj.check [] [] {goal} [forall-nonpositive-integer-elim {prop} [ev-int "1"] {intro}])', "false")

    def test_induction_hypothesis_is_scoped_and_decreases(self):
        atom = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        prop = f'[forall-nonpositive-integer "n" [implies {atom} {atom}]]'
        self.check(f'(sj.check [] [] {prop} [induct-nonpositive-integer "x" '
                   '[intro [hypothesis]] [intro [hypothesis]]])', "true")
        body = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        for amount, bound, expected in [("1", "0", "true"), ("2", "0", "false"),
                                        ("2", "-1", "true"), ("0", "0", "false"),
                                        ("-1", "0", "false")]:
            value = f'[ev-add [ev-var "x"] [ev-int "{amount}"]]'
            goal = body.replace('[ev-var "n"]', value)
            refs = f'[[integer-bound "x" "{bound}" below] ["x" integer]]'
            context = f'[[negative-induction-hypothesis "x" "n" {body}]]'
            self.check(f'(sj.check-context [] [] {refs} {context} {goal} '
                       f'[use-induction-hypothesis {value}])', expected)
            self.check(f'(sj.check-context [] [] {refs} [] {goal} '
                       f'[use-induction-hypothesis {value}])', "false")
            quant = f'[forall-nonpositive-integer "n" {body}]'
            self.check(f'(sj.check-context [] [] {refs} {context} {goal} '
                       f'[forall-nonpositive-integer-elim {quant} {value} [hypothesis]])', expected)

    def test_strong_induction_hypothesis_is_scoped_and_can_skip_predecessors(self):
        body = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        prop = f'[forall-nonnegative-integer "n" {body}]'
        proof = ('[induct-nonnegative-integer-strong "k" '
                 '[normalize-return [evaluate-known]] '
                 '[normalize-return [evaluate-known]]]')
        self.check(f'(sj.check [] [] {prop} {proof})', "true")
        from_two = ('[induct-nonnegative-integer-from-two-strong "k" '
                    '[normalize-return [evaluate-known]] '
                    '[normalize-return [evaluate-known]] '
                    '[normalize-return [evaluate-known]]]')
        self.check(f'(sj.check [] [] {prop} {from_two})', "true")

        refs = '[[integer-bound "k" "3" at-least] ["k" integer]]'
        context = f'[[strong-induction-hypothesis "k" "n" {body}]]'
        for amount, expected in [("-1", "true"), ("-2", "true"), ("-3", "true"),
                                 ("-4", "false"), ("0", "false"), ("1", "false")]:
            value = f'[ev-add [ev-var "k"] [ev-int "{amount}"]]'
            goal = body.replace('[ev-var "n"]', value)
            self.check(f'(sj.check-context [] [] {refs} {context} {goal} '
                       f'[use-strong-induction-hypothesis {value}])', expected)
            self.check(f'(sj.check-context [] [] {refs} [] {goal} '
                       f'[use-strong-induction-hypothesis {value}])', "false")

    def test_capture_and_shadowing(self):
        body = '[forall-nonpositive-integer "y" [returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]]'
        self.check(f'(sj.capture-free? "n" [ev-var "y"] {body})', "false")
        self.check(f'(= (sj.substitute "y" [ev-int "-1"] {body}) {body})', "true")
        self.check(f'(sj.valid-proposition? [] [forall-integer "y" {body}] [])', "false")
