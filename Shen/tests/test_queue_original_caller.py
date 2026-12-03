"""Exact original queue law at its zero-index caller branch."""
import json
import copy
from pathlib import Path
import unittest

import test_otp_unzip_worker as fixture
import test_return_judgment as judgment

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class QueueOriginalCaller(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_zero_branch_original_guard_only(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda x: f'[ev-var "{x}"]'
        c = lambda x, xs: f'[ev-cons {x} {xs}]'
        zero, nil = '[ev-int "0"]', '[ev-nil]'
        rear, front = v("rear"), v("front")
        queue = f'[ev-tuple [{rear} {front}]]'
        proper = lambda xs: f'[returns "Elixir.QueueProofsTest" "proper_list" [{xs}] [ev-atom "true"]]'
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        req = (f'[returns "Elixir.QueueProofsTest" "split_preserves_ordered_partition:requires" '
               f'[{zero} {queue}] [ev-atom "true"]]')
        valid = f'[returns "Elixir.QueueProofsTest" "valid_queue" [{queue}] [ev-atom "true"]]'
        ensure = (f'[returns "Elixir.QueueProofsTest" "split_preserves_ordered_partition:ensures" '
                  f'[{zero} {queue}] [ev-atom "true"]]')

        # Proper lists have a length. This is the same checked induction as
        # test_queue_original_guard, embedded here rather than assumed.
        len_result = lambda xs: f'[exists "n" {length(xs, v("n"))}]'
        len_body = lambda xs: f'[implies {proper(xs)} {len_result(xs)}]'
        len_thm = f'[forall "xs" {len_body(v("xs"))}]'
        tail_length = length(v("tail"), v("size"))
        ih = f'[apply {proper(v("tail"))} [hypothesis] [list-predicate-tail]]'
        len_cons = (f'[intro [exists-elim {len_result(v("tail"))} "size" {ih} '
                    f'[with-length-result {v("tail")} "size" [hypothesis] '
                    f'[with-list-length "tail" {v("size")} [hypothesis] '
                    f'[exists-intro [ev-add {v("size")} [ev-int "1"]] '
                    '[normalize-return [evaluate-known]]]]]]]')
        len_proof = (f'[induct-list "head" "tail" '
                     f'[intro [exists-intro {zero} [evaluate-known]]] {len_cons} [vacuous]]')

        def op(module, name):
            def call(xs, acc, out):
                return f'[returns "{module}" "{name}" [{xs} {acc}] {out}]'
            def body(xs):
                return f'[implies {proper(xs)} [forall "acc" [exists "out" {call(xs, v("acc"), v("out"))}]]]'
            thm = f'[forall "xs" {body(v("xs"))}]'
            arg = c(v("head"), v("a")) if name == "reverse" else v("a")
            output = v("r") if name == "reverse" else c(v("head"), v("r"))
            rec = call(v("tail"), arg, v("r"))
            rec_exists = f'[exists "out" {call(v("tail"), arg, v("out"))}]'
            quantified = f'[forall "acc" [exists "out" {call(v("tail"), v("acc"), v("out"))}]]'
            obtain = (f'[forall-elim {quantified} {arg} '
                      f'[apply {proper(v("tail"))} [hypothesis] [list-predicate-tail]]]')
            cons = (f'[intro [forall-intro "a" [exists-elim {rec_exists} "r" {obtain} '
                    f'[exists-intro {output} [with-fact {rec} [hypothesis] [evaluate-known]]]]]]')
            proof = (f'[induct-list "head" "tail" [intro [forall-intro "a" '
                     f'[exists-intro {v("a")} [evaluate-known]]]] {cons} [vacuous]]')
            return thm, proof, call

        rev_thm, rev_proof, reverse = op("Erlang.lists", "reverse")
        app_thm, app_proof, append = op("Erlang.erlang", "++")
        valid_proof = f'[andalso-path ["left" "right"] {req} [hypothesis]]'
        rear_proof = f'[andalso-part "left" {valid} {valid_proof}]'
        front_proof = f'[andalso-part "right" {valid} {valid_proof}]'
        def len_obtain(xs, proof):
            return f'[apply {proper(xs)} [forall-elim {len_thm} {xs} [hypothesis]] {proof}]'
        def op_obtain(thm, call, xs, acc, premise_proof):
            quantified = f'[forall "acc" [exists "out" {call(xs, v("acc"), v("out"))}]]'
            return (f'[forall-elim {quantified} {acc} '
                    f'[apply {proper(xs)} [forall-elim {thm} {xs} [hypothesis]] {premise_proof}]]')
        rev_exists = f'[exists "out" {reverse(rear, nil, v("out"))}]'
        app_exists = f'[exists "out" {append(front, v("backwards"), v("out"))}]'
        rev_fact = reverse(rear, nil, v("backwards"))
        app_fact = append(front, v("backwards"), v("items"))
        list_fact = f'[returns "Erlang.queue" "to_list" [{queue}] {v("items")}]'
        finish = (f'[with-fact {rev_fact} [hypothesis] [with-fact {app_fact} [hypothesis] '
                  f'[with-fact {list_fact} [evaluate-known] [evaluate-known]]]]')
        finish_inner = finish
        finish = (f'[exists-elim {app_exists} "items" '
                  f'{op_obtain(app_thm, append, front, v("backwards"), front_proof)} {finish}]')
        finish = (f'[exists-elim {rev_exists} "backwards" '
                  f'{op_obtain(rev_thm, reverse, rear, nil, rear_proof)} {finish}]')
        finish = (f'[with-list-length "front" {v("nf")} [hypothesis] '
                  f'[with-list-length "rear" {v("nr")} [hypothesis] {finish}]]')
        finish = (f'[with-length-result {front} "nf" [hypothesis] '
                  f'[with-length-result {rear} "nr" [hypothesis] {finish}]]')
        finish = (f'[exists-elim {len_result(front)} "nf" {len_obtain(front, front_proof)} {finish}]')
        finish = (f'[exists-elim {len_result(rear)} "nr" {len_obtain(rear, rear_proof)} {finish}]')
        proof = (f'[with-aux {len_thm} {len_proof} [with-aux {rev_thm} {rev_proof} '
                 f'[with-aux {app_thm} {app_proof} [intro {finish}]]]]')
        goal = f'[implies {req} {ensure}]'
        refs = '[["rear" bound] ["front" bound]]'
        self.check(f'(sj.check {fs} [validated-calls] {len_thm} {len_proof})', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {rev_thm} {rev_proof})', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {app_thm} {app_proof})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{req}] {proper(rear)} {rear_proof})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{req}] {proper(front)} {front_proof})', 'true')
        ctx = f'[{req} {len_thm} {rev_thm} {app_thm}]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} {ctx} {len_result(rear)} {len_obtain(rear, rear_proof)})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} {ctx} {rev_exists} {op_obtain(rev_thm, reverse, rear, nil, rear_proof)})', 'true')
        deeprefs = '[["rear" bound] ["front" bound] ["nr" integer] ["nf" integer] ["backwards" bound] ["items" bound] [list-length "rear" [ev-var "nr"]] [list-length "front" [ev-var "nf"]]]'
        deepctx = f'[{req} {len_thm} {rev_thm} {app_thm} {rev_fact} {app_fact}]'
        list_proof = f'[with-fact {rev_fact} [hypothesis] [with-fact {app_fact} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {deeprefs} {deepctx} {list_fact} {list_proof})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {deeprefs} {deepctx} {ensure} {finish_inner})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {proof})', 'true')
        changed = copy.deepcopy(files)
        halves = changed[1]["contents"][4]["body"]["cases"][0]["body"]["values"][0]["elements"]
        halves[0], halves[1] = halves[1], halves[0]
        bad = '[' + ' '.join(map(fixture.data, changed)) + ']'
        self.check(f'(sj.check-context {bad} [validated-calls] {refs} [] {goal} {proof})', 'false')

    def test_original_guard_implies_list_operation_totality(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda x: f'[ev-var "{x}"]'
        c = lambda x, y: f'[ev-cons {x} {y}]'
        proper = lambda xs: f'[returns "Elixir.QueueProofsTest" "proper_list" [{xs}] [ev-atom "true"]]'
        for name, module in (("reverse", "Erlang.lists"), ("++", "Erlang.erlang")):
            def call(xs, acc, out):
                return f'[returns "{module}" "{name}" [{xs} {acc}] {out}]'
            def body(xs):
                return (f'[implies {proper(xs)} [forall "acc" '
                        f'[exists "out" {call(xs, v("acc"), v("out"))}]]]')
            theorem = f'[forall "xs" {body(v("xs"))}]'
            nil = f'[intro [forall-intro "a" [exists-intro {v("a")} [evaluate-known]]]]'
            arg = c(v("head"), v("a")) if name == "reverse" else v("a")
            output = v("r") if name == "reverse" else c(v("head"), v("r"))
            recur = call(v("tail"), arg, v("r"))
            rec_exists = f'[exists "out" {call(v("tail"), arg, v("out"))}]'
            quantified = f'[forall "acc" [exists "out" {call(v("tail"), v("acc"), v("out"))}]]'
            obtain = (f'[forall-elim {quantified} {arg} '
                      f'[apply {proper(v("tail"))} [hypothesis] [list-predicate-tail]]]')
            cons = (f'[intro [forall-intro "a" [exists-elim {rec_exists} "r" {obtain} '
                    f'[exists-intro {output} [with-fact {recur} [hypothesis] [evaluate-known]]]]]]')
            proof = f'[induct-list "head" "tail" {nil} {cons} [vacuous]]'
            with self.subTest(operation=name):
                self.check(f'(sj.check {fs} [validated-calls] {theorem} {proof})', 'true')

    def test_zero_index_with_checked_queue_facts(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        q = f'[ev-tuple [{v("rear")} {v("front")}]]'
        zero = '[ev-int "0"]'
        req = (f'[returns "Elixir.QueueProofsTest" '
               f'"split_preserves_ordered_partition:requires" [{zero} {q}] [ev-atom "true"]]')
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        rear_len = length(v("rear"), v("nr"))
        front_len = length(v("front"), v("nf"))
        to_list = f'[returns "Erlang.queue" "to_list" [{q}] {v("items")}]'
        goal = (f'[returns "Elixir.QueueProofsTest" '
                f'"split_preserves_ordered_partition:ensures" [{zero} {q}] [ev-atom "true"]]')
        refs = '[["rear" bound] ["front" bound] ["nr" integer] ["nf" integer] ["items" bound]]'
        proof = (f'[intro [intro [intro [intro '
                 f'[with-list-length "rear" {v("nr")} [hypothesis] '
                 f'[with-list-length "front" {v("nf")} [hypothesis] '
                 f'[with-fact {to_list} [hypothesis] [evaluate-known]]]]]]]]')
        theorem = goal
        for premise in reversed([req, rear_len, front_len, to_list]):
            theorem = f'[implies {premise} {theorem}]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {theorem} {proof})', 'true')
        valid = f'[returns "Elixir.QueueProofsTest" "valid_queue" [{q}] [ev-atom "true"]]'
        project = f'[andalso-path ["left" "right"] {req} [hypothesis]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{req}] {valid} {project})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {valid} {project})', 'false')
        wrong = project.replace('["left" "right"]', '["right" "left"]')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{req}] {valid} {wrong})', 'false')
