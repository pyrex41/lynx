"""Symbolic checks against workers translated from pinned OTP 29.1.2."""
import json
from pathlib import Path
import unittest

import test_return_judgment as judgment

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


if __name__ == "__main__":
    unittest.main()
