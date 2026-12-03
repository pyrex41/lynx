"""Scope checks for the proposed McCarthy-91 negative induction motive.

These are calculus probes, not a certificate for either source law.
"""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST")
class McCarthyInductionProbe(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_shifted_exact_return_hypothesis(self):
        # P(n) := f91(101 + n) returns exactly 91. The two jumps are
        # respectively the outer call in the near branch and the inner call
        # in the far branch. Both must stay in the nonpositive domain.
        n = '[ev-var "n"]'
        argument = f'[ev-add [ev-int "101"] {n}]'
        body = ('[returns "Elixir.SVBench.McCarthy91Test" "f91" '
                f'[{argument}] [ev-int "91"]]')
        context = f'[[negative-induction-hypothesis "k" "n" {body}]]'
        for amount, bound, expected in [
            ("1", "0", "true"), ("11", "-10", "true"),
            ("11", "-9", "false"), ("0", "0", "false")
        ]:
            shift = f'[ev-add [ev-var "k"] [ev-int "{amount}"]]'
            goal = body.replace(n, shift)
            refs = f'[[integer-bound "k" "{bound}" below] ["k" integer]]'
            proof = f'[use-induction-hypothesis {shift}]'
            self.check(f'(sj.check-context [] [] {refs} {context} {goal} {proof})',
                       expected)
            self.check(f'(sj.check-context [] [] {refs} [] {goal} {proof})', "false")
            self.check(f'(sj.check-context [] [] {refs} {context} '
                       f'{goal.replace(chr(34) + "91" + chr(34), chr(34) + "92" + chr(34))} '
                       f'{proof})', "false")

    def test_signed_nonpositive_witness_boundary(self):
        value = '[ev-add [ev-var "x"] [ev-int "-101"]]'
        for bound, expected in [("102", "true"), ("103", "false")]:
            refs = f'[[integer-bound "x" "{bound}" below] ["x" integer]]'
            self.check(f'(sj.nonpositive-integer-witness? {value} {refs})', expected)
        self.check(f'(sj.nonpositive-integer-witness? {value} '
                   '[[integer-bound "x" "102" below]])', "false")
        self.check('(sj.nonpositive-integer-witness? '
                   '[ev-add [ev-var "x"] [ev-int "-0101"]] '
                   '[[integer-bound "x" "102" below] ["x" integer]])', "false")
