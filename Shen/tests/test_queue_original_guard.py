"""Guard facts from the original queue law, not a replacement precondition."""
import json
import copy
from pathlib import Path
import unittest

import test_otp_unzip_worker as fixture
import test_return_judgment as judgment

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class QueueOriginalGuard(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_original_proper_list_has_length(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        proper = lambda xs: f'[returns "Elixir.QueueProofsTest" "proper_list" [{xs}] [ev-atom "true"]]'
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        result = lambda xs: f'[exists "n" {length(xs, v("n"))}]'
        body = lambda xs: f'[implies {proper(xs)} {result(xs)}]'
        theorem = f'[forall "xs" {body(v("xs"))}]'
        nil = '[intro [exists-intro [ev-int "0"] [evaluate-known]]]'
        tail_proper = proper(v("tail"))
        tail_result = result(v("tail"))
        tail_length = length(v("tail"), v("size"))
        ih = f'[apply {tail_proper} [hypothesis] [list-predicate-tail]]'
        inner = (f'[with-length-result {v("tail")} "size" [hypothesis] '
                 f'[with-list-length "tail" {v("size")} [hypothesis] '
                 f'[exists-intro [ev-add {v("size")} [ev-int "1"]] '
                 '[normalize-return [evaluate-known]]]]]')
        cons = f'[intro [exists-elim {tail_result} "size" {ih} {inner}]]'
        other = '[vacuous]'
        proof = f'[induct-list "head" "tail" {nil} {cons} {other}]'
        self.check(f'(sj.check {fs} [validated-calls] {theorem} {proof})', 'true')
        rear, front = v("rear"), v("front")
        pair = f'[ev-tuple [{rear} {front}]]'
        valid = f'[returns "Elixir.QueueProofsTest" "valid_queue" [{pair}] [ev-atom "true"]]'
        pair_goal = (f'[forall "rear" [forall "front" [implies {valid} '
                     f'[exists "nr" [exists "nf" [and {length(rear, v("nr"))} '
                     f'{length(front, v("nf"))}]]]]]]')
        lproof = f'[andalso-part "left" {valid} [hypothesis]]'
        rproof = f'[andalso-part "right" {valid} [hypothesis]]'
        lexists = f'[apply {proper(rear)} [forall-elim {theorem} {rear} [hypothesis]] {lproof}]'
        rexists = f'[apply {proper(front)} [forall-elim {theorem} {front} [hypothesis]] {rproof}]'
        pair_proof = (f'[with-aux {theorem} {proof} [forall-intro "rear0" [forall-intro "front0" '
                      f'[intro [exists-elim {result(v("rear0"))} "lr" '
                      f'{lexists.replace(rear, v("rear0")).replace(front, v("front0"))} '
                      f'[exists-elim {result(v("front0"))} "lf" '
                      f'{rexists.replace(rear, v("rear0")).replace(front, v("front0"))} '
                      f'[exists-intro {v("lr")} [exists-intro {v("lf")} '
                      '[and-intro [hypothesis] [hypothesis]]]]]]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {pair_goal} {pair_proof})', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {theorem} '
                   f'[induct-list "head" "tail" {nil} [intro [exists-intro [ev-int "0"] [evaluate-known]]] {other}])', 'false')
        mutated = copy.deepcopy(files)
        mutated[2]["contents"][0]["body"]["cases"][2]["body"]["values"][0]["value"] = "true"
        bad = '[' + ' '.join(map(fixture.data, mutated)) + ']'
        self.check(f'(sj.check {bad} [validated-calls] {theorem} {proof})', 'false')

    def test_length_refinement_requires_matching_checked_return(self):
        goal = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        fact = '[returns "Erlang.erlang" "length" [[ev-var "xs"]] [ev-var "n"]]'
        refs = '[["xs" bound] ["other" bound] ["n" bound]]'
        proof = '[with-length-result [ev-var "xs"] "n" [hypothesis] [evaluate-known]]'
        self.check(f'(sj.check-context [] [validated-calls] {refs} [{fact}] {goal} {proof})', 'true')
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {proof})', 'false')
        wrong = fact.replace('"xs"', '"other"')
        self.check(f'(sj.check-context [] [validated-calls] {refs} [{wrong}] {goal} {proof})', 'false')
