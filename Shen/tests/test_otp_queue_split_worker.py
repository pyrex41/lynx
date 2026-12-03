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

    def test_ordered_prefix_successor_composes_actual_operations(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda x: f'[ev-var "{x}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        append = lambda xs, tail, out: call("Erlang.erlang", "++", [xs, tail], out)
        reverse = lambda xs, acc, out: call("Erlang.lists", "reverse", [xs, acc], out)
        length = lambda xs, n: call("Erlang.erlang", "length", [xs], n)
        worker = lambda n, front, acc, out: call(
            "Erlang.queue", "split_f1_to_r2",
            [n, v("rear1"), front, acc, v("front2")], out)
        h, prefix, tail, acc = map(v, ("h", "prefix", "tail", "acc"))
        joined, rev, count = map(v, ("joined", "rev", "count"))
        answer = f'[ev-tuple [[ev-tuple [{rev} {v("front2")}]] [ev-tuple [{v("rear1")} {tail}]]]]'
        hypotheses = [
            append(prefix, tail, joined),
            reverse(prefix, cons(h, acc), rev),
            length(prefix, count),
            worker(count, joined, cons(h, acc), answer),
        ]
        conclusions = [
            append(cons(h, prefix), tail, cons(h, joined)),
            reverse(cons(h, prefix), acc, rev),
            length(cons(h, prefix), f'[ev-add {count} [ev-int "1"]]'),
            worker(f'[ev-add {count} [ev-int "1"]]', cons(h, joined), acc, answer),
        ]
        proofs = ['[evaluate-known]', '[evaluate-known]',
                  f'[with-list-length "prefix" {count} [hypothesis] [normalize-return [evaluate-known]]]',
                  '[evaluate-known]']
        conjunction = conclusions[-1]
        proof = proofs[-1]
        for prop, item_proof in reversed(list(zip(conclusions[:-1], proofs[:-1]))):
            conjunction = f'[and {prop} {conjunction}]'
            proof = f'[and-intro {item_proof} {proof}]'
        for fact in reversed(hypotheses):
            proof = f'[with-fact {fact} [hypothesis] {proof}]'
        goal = conjunction
        for fact in reversed(hypotheses):
            goal = f'[implies {fact} {goal}]'
            proof = f'[intro {proof}]'
        refs = ('[["h" bound] ["prefix" bound] ["tail" bound] ["acc" bound] '
                '["joined" bound] ["rev" bound] ["rear1" bound] ["front2" bound] '
                '["count" integer] [integer-bound "count" "0" at-least]]')
        for index, conclusion in enumerate(conclusions):
            individual = proofs[index]
            for fact in reversed(hypotheses):
                individual = f'[with-fact {fact} [hypothesis] {individual}]'
            with self.subTest(index=index):
                self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{" ".join(hypotheses)}] {conclusion} {individual})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {proof})', 'true')
        dropped = conclusions[0].replace(cons(h, joined), joined)
        wrong_goal = goal.replace(conclusions[0], dropped)
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {wrong_goal} {proof})', 'false')
        reversed_head = conclusions[0].replace(cons(h, joined), cons(joined, h))
        wrong_goal = goal.replace(conclusions[0], reversed_head)
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {wrong_goal} {proof})', 'false')

    def test_front_worker_unbounded_prefix_totality(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        shen_files = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        dec = lambda n: f'[ev-add {n} [ev-int "-1"]]'
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        worker = lambda n, xs, r1, r2, f2, out: (
            f'[returns "Erlang.queue" "split_f1_to_r2" [{n} {r1} {xs} {r2} {f2}] {out}]')
        add = lambda a, b: f'[ev-add {a} {b}]'
        def parameters(n, extra):
            result = worker(n, v("xs"), v("r1"), v("r2"), v("f2"), v("out"))
            p = f'[implies {length(v("xs"), add(n, extra))} [exists "out" {result}]]'
            for name in reversed(["xs", "r1", "r2", "f2"]):
                p = f'[forall "{name}" {p}]'
            return p
        def body(n):
            return f'[forall-nonnegative-integer "extra" {parameters(n, v("extra"))}]'
        theorem = f'[forall-nonnegative-integer "n" {body(v("n"))}]'
        intros = lambda p: ('[forall-nonnegative-integer-intro "spare" [forall-intro "source" [forall-intro "rear1" '
                            '[forall-intro "rear2" [forall-intro "front2" '
                            f'[intro {p}]]]]]]')
        tuple_value = (f'[ev-tuple [[ev-tuple [{v("rear2")} {v("front2")}]] '
                       f'[ev-tuple [{v("rear1")} {v("source")}]]]]')
        base = intros(f'[exists-intro {tuple_value} [evaluate-known]]')
        n = v("index")
        tail = v("tail")
        head = v("head")
        tail_length = length(tail, add(dec(n), v("spare")))
        recursive = worker(dec(n), tail, v("rear1"), cons(head, v("rear2")), v("front2"), v("out"))
        recursive_exists = f'[exists "out" {recursive}]'
        ih = (f'[forall-elim-many {parameters(dec(n), v("spare"))} [{tail} {v("rear1")} '
              f'{cons(head, v("rear2"))} {v("front2")}] '
              f'[forall-nonnegative-integer-elim {body(dec(n))} {v("spare")} '
              f'[forall-nonnegative-integer-elim {theorem} {dec(n)} [hypothesis]]]]')
        derived = length(tail, dec(add(n, v("spare"))))
        tail_proof = (f'[apply {derived} [intro [normalize-return [hypothesis]]] '
                      f'[length-cons-tail {head} [hypothesis]]]')
        obtain = f'[apply {tail_length} {ih} {tail_proof}]'
        cons_case = (f'[exists-elim {recursive_exists} "found" {obtain} '
                     f'[exists-intro {v("found")} '
                     f'[with-fact {recursive.replace(v("out"), v("found"))} [hypothesis] [evaluate-known]]]]')
        nil_case = f'[length-empty-contradiction {add(n, v("spare"))} [hypothesis]]'
        other_case = f'[length-nonlist-contradiction "source" {add(n, v("spare"))} [hypothesis]]'
        step = intros(f'[cases-list "source" "head" "tail" {nil_case} {cons_case} {other_case}]')
        proof = f'[induct-nonnegative-integer "index" {base} {step}]'
        self.check(f'(sj.check {shen_files} [validated-calls] {body("[ev-int " + chr(34) + "0" + chr(34) + "]")} {base})', 'true')
        context = f'[[induction-hypothesis "index" "n" {body(v("n"))}] {length(cons(head,tail),add(n,v("spare")))}]'
        refs = '[["head" bound] ["tail" bound] ["source" bound] ["rear1" bound] ["rear2" bound] ["front2" bound] [integer-bound "spare" "0" at-least] ["spare" integer] [integer-bound "index" "1" at-least] ["index" integer]]'
        cons_goal = f'[exists "out" {worker(n, cons(head,tail), v("rear1"), v("rear2"), v("front2"), v("out"))}]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} {context} {tail_length} {tail_proof})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} {context} {recursive_exists} {obtain})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} {context} {cons_goal} {cons_case})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] [[integer-bound "index" "1" at-least] ["index" integer]] '
                   f'[[induction-hypothesis "index" "n" {body(v("n"))}]] {body(n)} {step})', 'true')
        self.check(f'(sj.check {shen_files} [validated-calls] {theorem} {proof})', 'true')
        mutated = copy.deepcopy(files)
        args = mutated[1]["contents"][2]["body"]["cases"][1]["body"]["body"]["args"]
        args[3] = args[3]["tail"]
        mutant_files = '[' + ' '.join(map(fixture.data, mutated)) + ']'
        self.check(f'(sj.check {mutant_files} [validated-calls] {theorem} {proof})', 'false')

    def test_front_step_transfers_length_constraint_to_tail(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        shen_files = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        add = lambda x, y: f'[ev-add {x} {y}]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        length = lambda xs, size: f'[returns "Erlang.erlang" "length" [{xs}] {size}]'
        worker = lambda n, xs, acc: (
            f'[returns "Erlang.queue" "split_f1_to_r2" [{n} {v("rear1")} '
            f'{xs} {acc} {v("front2")}] {v("out")}]')
        decrement = add(v("index"), '[ev-int "-1"]')
        whole_size = add(v("index"), v("extra"))
        whole_length = length(cons(v("head"), v("tail")), whole_size)
        tail_length = length(v("tail"), add(decrement, v("extra")))
        derived_length = length(v("tail"), add(whole_size, '[ev-int "-1"]'))
        recursive = worker(decrement, v("tail"), cons(v("head"), v("rear2")))
        whole = worker(v("index"), cons(v("head"), v("tail")), v("rear2"))
        ih = f'[implies {tail_length} {recursive}]'
        goal = f'[implies {whole_length} [implies {ih} {whole}]]'
        length_proof = (f'[apply {derived_length} [intro [normalize-return [hypothesis]]] '
                        f'[length-cons-tail {v("head")} [hypothesis]]]')
        proof = (f'[intro [intro [with-fact {recursive} [apply {tail_length} [hypothesis] '
                 f'{length_proof}] [evaluate-known]]]]')
        refs = ('[["index" integer] [integer-bound "index" "1" at-least] '
                '["extra" integer] ["head" bound] ["tail" bound] ["rear1" bound] '
                '["rear2" bound] ["front2" bound] ["out" bound]]')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [{whole_length}] {derived_length} [length-cons-tail {v("head")} [hypothesis]])', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [{whole_length}] {tail_length} {length_proof})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] {goal} {proof})', 'true')
        wrong = goal.replace(add(decrement, v("extra")), add(v("index"), v("extra")))
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} [] {wrong} {proof})', 'false')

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
