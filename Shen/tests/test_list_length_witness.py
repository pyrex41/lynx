"""A length witness is derived from a return fact and remains lexical."""
import unittest
import test_return_judgment


@unittest.skipUnless(test_return_judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class ListLengthWitnessTests(unittest.TestCase):
    check = test_return_judgment.ReturnJudgmentTests.check

    def test_checked_tail_length_and_concrete_prefix(self):
        tail = '[ev-var "tail"]'
        n = '[ev-var "n"]'
        fact = f'[returns "Erlang.erlang" "length" [{tail}] {n}]'
        prefix = f'[ev-cons [ev-int "7"] [ev-cons [ev-atom "a"] {tail}]]'
        size = '[ev-add [ev-var "n"] [ev-int "2"]]'
        goal = f'[returns "Erlang.erlang" "length" [{prefix}] {size}]'
        witness = '[with-list-length "tail" [ev-var "n"] [hypothesis] [evaluate-known]]'
        refs = '[["tail" bound] ["n" integer]]'
        self.check(f'(sj.check-context [] [] {refs} [{fact}] {goal} {witness})', 'true')
        self.check(f'(sj.check-context [] [] {refs} [] {goal} {witness})', 'false')
        self.check(f'(sj.check-context [] [] {refs} [{fact}] {goal} [evaluate-known])', 'false')
        wrong = goal.replace('[ev-int "2"]', '[ev-int "3"]')
        self.check(f'(sj.check-context [] [] {refs} [{fact}] {wrong} {witness})', 'false')
        is_list = f'[returns "Erlang.erlang" "is_list" [{tail}] [ev-atom "true"]]'
        self.check(f'(sj.check-context [] [] {refs} [{fact}] {is_list} {witness})', 'true')
        self.check(f'(sj.check-context [] [] {refs} [] {is_list} [evaluate-known])', 'false')
        self.check(f'(sj.check-context [] [] [["tail" bound] ["n" bound]] [{fact}] {goal} {witness})', 'false')

    def test_improper_and_unrelated_tails_cannot_supply_a_witness(self):
        bad = '[ev-cons [ev-int "1"] [ev-atom "bad"]]'
        length = f'[returns "Erlang.erlang" "length" [{bad}] [ev-int "1"]]'
        self.check(f'(sj.check [] [] {length} [evaluate-known])', 'false')
        fact = '[returns "Erlang.erlang" "length" [[ev-var "other"]] [ev-int "1"]]'
        goal = '[returns "Erlang.erlang" "is_list" [[ev-var "tail"]] [ev-atom "true"]]'
        proof = '[with-list-length "tail" [ev-int "1"] [hypothesis] [evaluate-known]]'
        self.check(f'(sj.check-context [] [] [["tail" bound] ["other" bound]] [{fact}] {goal} {proof})', 'false')

    def test_length_normalization_uses_both_bounds_on_nested_summand(self):
        fact = '[returns "Erlang.erlang" "length" [[ev-var "tail"]] [ev-var "n"]]'
        prefix = '[ev-cons [ev-int "7"] [ev-cons [ev-int "8"] [ev-var "tail"]]]'
        goal = f'[returns "Erlang.erlang" "length" [{prefix}] [ev-add [ev-var "k"] [ev-var "n"]]]'
        proof = '[with-list-length "tail" [ev-var "n"] [hypothesis] [normalize-return [evaluate-known]]]'
        for upper, expected in (('[integer-bound "k" "3" below]', 'true'),
                                ('[integer-bound "k" "4" below]', 'false'),
                                ('', 'false')):
            refs = f'[["tail" bound] ["n" integer] ["k" integer] [integer-bound "k" "2" at-least] {upper}]'
            self.check(f'(sj.check-context [] [] {refs} [{fact}] {goal} {proof})', expected)

    def test_recursive_length_hypothesis_matches_after_checked_arithmetic(self):
        refs = '[["tail" bound] ["other" bound] ["k" integer] ["n" integer]]'
        goal = '[returns "Erlang.erlang" "length" [[ev-var "tail"]] [ev-add [ev-var "k"] [ev-var "n"]]]'
        shifted = ('[ev-add [ev-add [ev-var "k"] [ev-int "-4"]]'
                   ' [ev-add [ev-var "n"] [ev-int "4"]]]')
        fact = f'[returns "Erlang.erlang" "length" [[ev-var "tail"]] {shifted}]'
        proof = '[normalize-return [hypothesis]]'
        self.check(f'(sj.check-context [] [] {refs} [{fact}] {goal} {proof})', 'true')
        wrong_size = fact.replace('[ev-int "4"]', '[ev-int "5"]')
        for context in ('[]', f'[{fact.replace("tail", "other")}]', f'[{wrong_size}]'):
            self.check(f'(sj.check-context [] [] {refs} {context} {goal} {proof})', 'false')
