"""Symbolic checks against queue split workers captured from the pinned OTP."""
import json
import copy
from pathlib import Path
import unittest

import test_otp_unzip_worker as fixture
import test_return_judgment as judgment

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class OtpQueueSplitWorker(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_front_worker_symbolic_successor_step(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        shen_files = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda h, t: f'[ev-cons {h} {t}]'
        call = lambda n, front, rear2: (
            '[returns "Erlang.queue" "split_f1_to_r2" '
            f'[{n} {v("rear1")} {front} {rear2} {v("front2")}] {v("out")}]')
        recursive = call(v("n"), v("tail"), cons(v("head"), v("rear2")))
        successor = f'[ev-add {v("n")} [ev-int "1"]]'
        whole = call(successor, cons(v("head"), v("tail")), v("rear2"))
        refs = '[["n" integer] [integer-bound "n" "0" at-least] ["head" bound] ["tail" bound] ["rear1" bound] ["rear2" bound] ["front2" bound] ["out" bound]]'
        proof = f'[intro [with-fact {recursive} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] [implies {recursive} {whole}] {proof})', 'true')
        wrong = recursive.replace(cons(v("head"), v("rear2")), v("rear2"))
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] [implies {wrong} {whole}] '
                   f'[intro [with-fact {wrong} [hypothesis] [evaluate-known]]])', 'false')
        mutated = copy.deepcopy(files)
        args = mutated[1]["contents"][2]["body"]["cases"][1]["body"]["body"]["args"]
        args[3] = args[3]["tail"]  # Deliberately drop the moved element.
        mutant_files = '[' + ' '.join(map(fixture.data, mutated)) + ']'
        self.check(f'(sj.check-context {mutant_files} [validated-calls] {refs} [] [implies {recursive} {whole}] {proof})', 'false')

    def test_rear_worker_symbolic_successor_step(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        shen_files = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda h, t: f'[ev-cons {h} {t}]'
        call = lambda n, rear, front2: (
            '[returns "Erlang.queue" "split_r1_to_f2" '
            f'[{n} {rear} {v("front1")} {v("rear2")} {front2}] {v("out")}]')
        recursive = call(v("n"), v("tail"), cons(v("head"), v("front2")))
        successor = f'[ev-add {v("n")} [ev-int "1"]]'
        whole = call(successor, cons(v("head"), v("tail")), v("front2"))
        refs = '[["n" integer] [integer-bound "n" "0" at-least] ["head" bound] ["tail" bound] ["front1" bound] ["rear2" bound] ["front2" bound] ["out" bound]]'
        proof = f'[intro [with-fact {recursive} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] [implies {recursive} {whole}] {proof})', 'true')
        wrong = recursive.replace(cons(v("head"), v("front2")), v("front2"))
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] [implies {wrong} {whole}] '
                   f'[intro [with-fact {wrong} [hypothesis] [evaluate-known]]])', 'false')
