"""Symbolic checks against workers translated from pinned OTP 29.1.2."""
import json
import copy
from pathlib import Path
import unittest

import test_return_judgment as judgment
import test_kernel as tk

ROOT = Path(__file__).resolve().parents[2]


def data(value):
    if value is None:
        return "jnull"
    if isinstance(value, bool):
        return "jtrue" if value else "jfalse"
    if isinstance(value, int):
        return f'[ji {json.dumps(str(value))}]'
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=True)
    if isinstance(value, list):
        return '[ja [' + ' '.join(map(data, value)) + ']]'
    return '[jo [' + ' '.join(f'[{data(k)} {data(v)}]' for k, v in value.items()) + ']]'


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class OtpUnzipWorker(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_scoped_pair_cases_are_exhaustive_and_fields_are_fresh(self):
        pair = {"kind": "tuple", "elements": [tk.var("a"), tk.var("b")], "span": []}
        body = {"kind": "match", "expressions": [tk.var(0)], "span": [], "cases": [
            {"patterns": [pair], "body": tk.returned(tk.atom("true")), "span": []},
            {"patterns": [tk.var("other")], "body": tk.returned(tk.atom("false")), "span": []},
        ]}
        files = '[' + ' '.join(map(data, tk.fixture(1, body)["files"])) + ']'
        atom = '[returns "Erlang.subject" "ensures" [[ev-var "x"]] [ev-atom "true"]]'
        goal = f'[implies {atom} {atom}]'
        good = '[cases-pair "x" "left" "right" [intro [evaluate-known]] [vacuous]]'
        prefix = f'(sj.check-context {files} [validated-calls] [["x" bound]] []'
        self.check(f'{prefix} {goal} {good})', 'true')
        for proof in (
            '[cases-pair "x" "left" "right" [intro [evaluate-known]]]',
            '[cases-pair "x" "left" "left" [intro [evaluate-known]] [vacuous]]',
            '[cases-pair "x" "x" "right" [intro [evaluate-known]] [vacuous]]',
            '[cases-pair "x" "left" "right" [intro [evaluate-known]] [hypothesis]]',
        ):
            self.check(f'{prefix} {goal} {proof})', 'false')
        escaped = '[returns "Erlang.erlang" "is_integer" [[ev-var "left"]] [ev-atom "true"]]'
        self.check(f'{prefix} {escaped} {good})', 'false')

    def test_symbolic_worker_base_reverses_both_accumulators(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        shen_files = '[' + ' '.join(map(data, files)) + ']'
        refs = '[["as" bound] ["bs" bound] ["left" bound] ["right" bound]]'
        left = '[returns "Erlang.lists" "reverse" [[ev-var "as"]] [ev-var "left"]]'
        right = '[returns "Erlang.lists" "reverse" [[ev-var "bs"]] [ev-var "right"]]'
        result = ('[returns "Erlang.lists" "unzip" [[ev-nil] [ev-var "as"] [ev-var "bs"]] '
                  '[ev-tuple [[ev-var "left"] [ev-var "right"]]]]')
        proof = (f'[intro [intro [with-fact {left} [hypothesis] '
                 f'[with-fact {right} [hypothesis] [evaluate-known]]]]]')
        goal = f'[implies {left} [implies {right} {result}]]'
        self.check(f'(sj.check-context {shen_files} [] {refs} [] {goal} {proof})', 'true')
        wrong = result.replace('[ev-var "left"] [ev-var "right"]', '[ev-var "right"] [ev-var "left"]')
        self.check(f'(sj.check-context {shen_files} [] {refs} [] '
                   f'[implies {left} [implies {right} {wrong}]] {proof})', 'false')

    def test_symbolic_worker_step_preserves_arbitrary_accumulators(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        shen_files = '[' + ' '.join(map(data, files)) + ']'
        refs = '[["x" bound] ["y" bound] ["tail" bound] ["as" bound] ["bs" bound] ["out" bound]]'
        tail = ('[returns "Erlang.lists" "unzip" [[ev-var "tail"] '
                '[ev-cons [ev-var "x"] [ev-var "as"]] '
                '[ev-cons [ev-var "y"] [ev-var "bs"]]] [ev-var "out"]]')
        whole = ('[returns "Erlang.lists" "unzip" '
                 '[[ev-cons [ev-tuple [[ev-var "x"] [ev-var "y"]]] [ev-var "tail"]] '
                 '[ev-var "as"] [ev-var "bs"]] [ev-var "out"]]')
        proof = f'[intro [with-fact {tail} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context {shen_files} [] {refs} [] [implies {tail} {whole}] {proof})', 'true')
        wrong = tail.replace('[ev-var "y"] [ev-var "bs"]', '[ev-var "x"] [ev-var "bs"]')
        self.check(f'(sj.check-context {shen_files} [] {refs} [] [implies {wrong} {whole}] '
                   f'[intro [with-fact {wrong} [hypothesis] [evaluate-known]]])', 'false')

    def test_generalized_cons_step_under_original_pair_list_requirement(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        shen_files = '[' + ' '.join(map(data, files)) + ']'
        refs = '[["tail" bound] ["as" bound] ["bs" bound]]'
        head = '[ev-var "h"]'
        left = '[ev-var "left"]'
        right = '[ev-var "right"]'
        recursive_template = ('[returns "Erlang.lists" "unzip" [[ev-var "tail"] '
                              '[ev-cons [ev-var "x"] [ev-var "as"]] '
                              '[ev-cons [ev-var "y"] [ev-var "bs"]]] [ev-var "v"]]')
        quantified = f'[forall "x" [forall "y" [exists "v" {recursive_template}]]]'
        recursive = recursive_template.replace('[ev-var "x"]', left).replace('[ev-var "y"]', right)
        recursive_exists = f'[exists "v" {recursive}]'
        recursive_witness = recursive.replace('[ev-var "v"]', '[ev-var "result"]')
        source = f'[ev-cons {head} [ev-var "tail"]]'
        requirement = f'[returns "Elixir.ListsProofsTest" "pair_list" [{source}] [ev-atom "true"]]'
        whole = f'[returns "Erlang.lists" "unzip" [{source} [ev-var "as"] [ev-var "bs"]] [ev-var "out"]]'
        goal = f'[forall "h" [implies {requirement} [implies {quantified} [exists "out" {whole}]]]]'
        witness = ('[forall-elim-many ' + quantified + ' [' + left + ' ' + right + '] [hypothesis]]')
        pair = (f'[intro [intro [exists-elim {recursive_exists} "result" {witness} '
                f'[exists-intro [ev-var "result"] [with-fact {recursive_witness} '
                f'[hypothesis] [evaluate-known]]]]]]')
        proof = f'[forall-intro "head" [cases-pair "head" "left" "right" {pair} [vacuous]]]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] {goal} {proof})', 'true')
        swapped = whole.replace('[ev-var "as"] [ev-var "bs"]', '[ev-var "bs"] [ev-var "as"]')
        mutation = f'[forall "h" [implies {requirement} [implies {quantified} [exists "out" {swapped}]]]]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] {mutation} {proof})', 'false')

    def test_original_pair_list_guard_implies_tail_guard(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        refs = '[["x" bound] ["y" bound] ["tail" bound]]'
        whole = ('[returns "Elixir.ListsProofsTest" "pair_list" '
                 '[[ev-cons [ev-tuple [[ev-var "x"] [ev-var "y"]]] [ev-var "tail"]]] [ev-atom "true"]]')
        tail = '[returns "Elixir.ListsProofsTest" "pair_list" [[ev-var "tail"]] [ev-atom "true"]]'
        proof = '[intro [pair-list-predicate-tail]]'

        def check_with(program, goal, expected):
            shen_files = '[' + ' '.join(map(data, program)) + ']'
            self.check(f'(sj.check-context {shen_files} [] {refs} [] {goal} {proof})', expected)

        check_with(files, f'[implies {whole} {tail}]', 'true')
        check_with(files, f'[implies {whole} {tail.replace(chr(34) + "true" + chr(34), chr(34) + "false" + chr(34))}]', 'false')
        check_with(files, f'[implies {whole.replace(chr(34) + "true" + chr(34), chr(34) + "false" + chr(34))} {tail}]', 'false')
        changed = copy.deepcopy(files)
        clause = changed[1]["contents"][0]["body"]["cases"][1]
        clause["body"]["args"][0]["name"] = 2
        check_with(changed, f'[implies {whole} {tail}]', 'false')
        changed = copy.deepcopy(files)
        changed[1]["contents"][0]["body"]["cases"][1]["body"] = tk.returned(tk.atom("true"))
        check_with(changed, f'[implies {whole} {tail}]', 'false')
        changed = copy.deepcopy(files)
        changed[1]["contents"][0]["body"]["cases"][1]["guard"] = tk.atom("true")
        check_with(changed, f'[implies {whole} {tail}]', 'false')


if __name__ == "__main__":
    unittest.main()
