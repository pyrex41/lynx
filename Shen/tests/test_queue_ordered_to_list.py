"""Checked ordered queue-to-list decomposition using append association."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import test_otp_unzip_worker as fixture
import test_return_judgment as judgment
import test_queue_split_decomposition as split_decomposition

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class QueueOrderedToList(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_reverse_prefix_witness_recovers_order_and_length(self):
        prefix, reversed_ = '[ev-var "prefix"]', '[ev-var "reversed"]'
        nil, size = '[ev-nil]', '[ev-int "3"]'
        forward = f'[returns "Erlang.lists" "reverse" [{prefix} {nil}] {reversed_}]'
        inverse = f'[returns "Erlang.lists" "reverse" [{reversed_} {nil}] {prefix}]'
        length = f'[returns "Erlang.erlang" "length" [{prefix}] {size}]'
        reversed_length = f'[returns "Erlang.erlang" "length" [{reversed_}] {size}]'
        refs = '[["prefix" bound] ["reversed" bound]]'
        for goal, proof in (
            (inverse, '[reverse-empty-involution [hypothesis]]'),
            (reversed_length, f'[reverse-empty-length {prefix} [hypothesis] [hypothesis]]'),
        ):
            context = f'[{forward} {length}]'
            self.check(f'(sj.check-context [] [validated-calls] {refs} {context} {goal} {proof})', 'true')
            self.check(f'(sj.check-context [] [validated-calls] {refs} [{length}] {goal} {proof})', 'false')

    def test_append_length_requires_all_three_matching_facts(self):
        p, s, out, n, m = [f'[ev-var "{x}"]' for x in ("p", "s", "out", "n", "m")]
        lp = f'[returns "Erlang.erlang" "length" [{p}] {n}]'
        ls = f'[returns "Erlang.erlang" "length" [{s}] {m}]'
        ap = f'[returns "Erlang.erlang" "++" [{p} {s}] {out}]'
        result = f'[returns "Erlang.erlang" "length" [{out}] [ev-add {n} {m}]]'
        proof = (f'[with-append-length {p} {s} "out" {n} {m} '
                 '[hypothesis] [hypothesis] [hypothesis] [evaluate-known]]')
        refs = '[["p" bound] ["s" bound] ["out" bound] ["n" integer] ["m" integer]]'
        facts = [lp, ls, ap]
        self.check(f'(sj.check-context [] [validated-calls] {refs} [{" ".join(facts)}] {result} {proof})', 'true')
        for index in range(3):
            missing = facts[:index] + facts[index + 1:]
            self.check(f'(sj.check-context [] [validated-calls] {refs} [{" ".join(missing)}] {result} {proof})', 'false')

    def test_to_list_concatenates_front_prefix_and_right_queue(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        append = lambda x, y, z: f'[returns "Erlang.erlang" "++" [{x} {y}] {z}]'
        reverse = lambda x, y, z: f'[returns "Erlang.lists" "reverse" [{x} {y}] {z}]'
        queue = lambda r, f: f'[ev-tuple [{r} {f}]]'
        to_list = lambda q, out: f'[returns "Erlang.queue" "to_list" [{q}] {out}]'
        ex = lambda n, p: f'[exists "{n}" {p}]'
        and_ = lambda p, q: f'[and {p} {q}]'
        impl = lambda p, q: f'[implies {p} {q}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        def observation(p, l, r, m):
            return ex("joined", and_(append(p, l, v("joined")),
                ex("result", and_(append(v("joined"), r, v("result")),
                                  append(p, m, v("result"))))))
        def tail_body(p):
            a = impl(length(p, v("size")),
                     impl(append(v("left"), v("right"), v("merged")),
                          observation(p, v("left"), v("right"), v("merged"))))
            a = f'[forall-integer "size" {a}]'
            for n in reversed(["left", "right", "merged"]):
                a = all_(n, a)
            return a
        assoc = all_("prefix", tail_body(v("prefix")))
        h, t, l, r, m, size = map(v, ("h", "t", "l", "r", "merged_value", "m"))
        prev = f'[ev-add {size} [ev-int "-1"]]'
        joined, result = v("joined_tail"), v("associated_tail")
        premise = append(l, r, m)
        rec_initial = append(t, l, joined)
        rec_left, rec_right = append(joined, r, result), append(t, m, result)
        rec_inner = ex("result", and_(append(joined, r, v("result")), append(t, m, v("result"))))
        rec_obs = observation(t, l, r, m)
        ih = f'[forall-elim-many {tail_body(t)} [{l} {r} {m} {prev}] [hypothesis]]'
        len_prev = length(t, prev)
        step = (f'[exists-elim {rec_obs} "joined_tail" '
                f'[apply {premise} [apply {len_prev} {ih} '
                f'[length-cons-tail {h} [normalize-return [hypothesis]]]] [hypothesis]] '
                f'[exists-elim {rec_inner} "associated_tail" [and-right {rec_initial} [hypothesis]] '
                f'[with-fact {rec_initial} [and-left {rec_inner} [hypothesis]] '
                f'[with-fact {rec_left} [and-left {rec_right} [hypothesis]] '
                f'[with-fact {rec_right} [and-right {rec_left} [hypothesis]] '
                f'[exists-intro {cons(h, joined)} [and-intro [evaluate-known] '
                f'[exists-intro {cons(h, result)} [and-intro [evaluate-known] [evaluate-known]]]]]]]]]]')
        nil_case = (f'[exists-intro {l} [and-intro [evaluate-known] '
                    f'[exists-intro {m} [and-intro [hypothesis] [evaluate-known]]]]]')
        intro = lambda p: ('[forall-intro "l" [forall-intro "r" [forall-intro "merged_value" '
                           f'[forall-integer-intro "m" [intro [intro {p}]]]]]]')
        assoc_proof = (f'[induct-list "h" "t" {intro(nil_case)} {intro(step)} '
                       f'{intro(f"[length-nonlist-contradiction {chr(34)}prefix{chr(34)} {size} [hypothesis]]")}]')
        self.assertEqual(assoc_proof.count('['), assoc_proof.count(']'), assoc_proof)
        self.check(f'(sj.check {fs} [validated-calls] {assoc} {assoc_proof})', 'true')

        # Given checked lengths and reverse/append facts, construct the front
        # and prove both actual queue:to_list calls and their ordered append.
        p, suffix, back, right, rear, n = map(v, ("p", "rest_witness", "back", "right_witness", "rear", "n"))
        len_p = length(p, n)
        len_rear = length(rear, v("nr"))
        len_suffix = length(suffix, v("ns"))
        rev_back = reverse(rear, '[ev-nil]', back)
        right_append = append(suffix, back, right)
        obs = observation(p, suffix, back, right)
        # The integer binder is inside four ordinary binders; specialize them
        # in order before instantiating the size.
        inner_integer = f'[forall-integer "size" {impl(length(p, v("size")), impl(right_append, obs))}]'
        assoc_at_p = (f'[forall-elim-many {assoc} [{p} {suffix} {back} {right}] [hypothesis]]')
        specialize = f'[forall-integer-elim {inner_integer} {n} {assoc_at_p}]'
        obtain = f'[apply {right_append} [apply {len_p} {specialize} [hypothesis]] [hypothesis]]'
        full, whole = v("full"), v("whole")
        first_append = append(p, suffix, full)
        full_append = append(full, back, whole)
        ordered = append(p, right, whole)
        rest = ex("result", and_(append(full, back, v("result")), append(p, right, v("result"))))
        target_ordered = append(p, right, v("output_whole"))
        target = ex("output_front", ex("output_whole", and_(
                    append(p, suffix, v("output_front")),
                    and_(to_list(queue(rear, v("output_front")), v("output_whole")),
                         and_(to_list(queue(rear, suffix), right), target_ordered)))))
        # Facts about the actual operations are derived from the association
        # witness and used only in their lexical scope.
        body = (f'[exists-intro {full} [exists-intro {whole} '
                f'[and-intro [and-left {rest} [hypothesis]] [and-intro [evaluate-known] '
                f'[and-intro [evaluate-known] [and-right {full_append} [hypothesis]]]]]]]')
        deepest = body
        body = (f'[with-fact {rev_back} [hypothesis] [with-fact {right_append} [hypothesis] '
                f'[with-fact {full_append} [and-left {ordered} [hypothesis]] {body}]]]')
        body = (f'[with-list-length "rear" {v("nr")} [hypothesis] '
                f'[with-list-length "rest_witness" {v("ns")} [hypothesis] '
                f'[with-append-length {p} {suffix} "full" {n} {v("ns")} '
                f'[hypothesis] [hypothesis] [and-left {rest} [hypothesis]] {body}]]]')
        before_elim = body
        body = (f'[exists-elim {obs} "full" {obtain} '
                f'[exists-elim {rest} "whole" [and-right {first_append} [hypothesis]] {body}]]')
        proof = f'[with-aux {assoc} {assoc_proof} [intro [intro [intro [intro [intro {body}]]]]]]'
        theorem = impl(len_p, impl(len_rear, impl(len_suffix, impl(rev_back, impl(right_append, target)))))
        refs = '[["p" bound] ["rest_witness" bound] ["back" bound] ["right_witness" bound] ["rear" bound] ["n" integer] ["nr" integer] ["ns" integer]]'
        ctx = f'[{assoc} {len_p} {rev_back} {right_append}]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} {ctx} {inner_integer} {assoc_at_p})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} {ctx} {obs} {obtain})', 'true')
        deeprefs = '[["p" bound] ["rest_witness" bound] ["back" bound] ["right_witness" bound] ["rear" bound] ["n" integer] ["nr" integer] ["ns" integer] ["full" bound] ["whole" bound] [list-length "rear" [ev-var "nr"]] [list-length "rest_witness" [ev-var "ns"]] [list-length "full" [ev-add [ev-var "n"] [ev-var "ns"]]]]'
        deepctx = f'[{assoc} {len_p} {len_rear} {len_suffix} {rev_back} {right_append} [and {first_append} {rest}] [and {full_append} {ordered}]]'
        deep_proof = (f'[with-fact {rev_back} [hypothesis] [with-fact {right_append} [hypothesis] '
                      f'[with-fact {full_append} [and-left {ordered} [hypothesis]] {deepest}]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {deeprefs} {deepctx} {target} {deep_proof})', 'true')
        before_ctx = f'[{assoc} {len_p} {len_rear} {len_suffix} {rev_back} {right_append} [and {first_append} {rest}] [and {full_append} {ordered}]]'
        before_refs = '[["p" bound] ["rest_witness" bound] ["back" bound] ["right_witness" bound] ["rear" bound] ["n" integer] ["nr" integer] ["ns" integer] ["full" bound] ["whole" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {before_refs} {before_ctx} {target} {before_elim})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {theorem} {proof})', 'true')
        wrong = theorem.replace(target_ordered, append(right, p, v("output_whole")))
        self.assertNotEqual(wrong, theorem)
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {wrong} {proof})', 'false')
        # Reconcile the association witness with the *existing* front from the
        # caller, rather than proving only that some compatible front exists.
        source = v("source")
        known_front = append(p, suffix, source)
        fixed_result = ex("output_whole", and_(
            to_list(queue(rear, full), v("output_whole")),
            and_(to_list(queue(rear, suffix), right),
                 and_(append(full, back, v("output_whole")), target_ordered))))
        fixed_goal = fixed_result.replace(full, source)
        fixed_inner = (f'[exists-intro {whole} [and-intro [evaluate-known] '
                       '[and-intro [evaluate-known] [hypothesis]]]]')
        fixed_inner = (f'[with-fact {rev_back} [hypothesis] [with-fact {right_append} [hypothesis] '
                       f'[with-fact {full_append} [and-left {ordered} [hypothesis]] {fixed_inner}]]]')
        fixed_inner = (f'[with-list-length "rear" {v("nr")} [hypothesis] '
                       f'[with-list-length "rest_witness" {v("ns")} [hypothesis] '
                       f'[with-append-length {p} {suffix} "full" {n} {v("ns")} '
                       f'[hypothesis] [hypothesis] [and-left {rest} [hypothesis]] {fixed_inner}]]]')
        fixed_next = f'[exists-elim {rest} "whole" [and-right {first_append} [hypothesis]] {fixed_inner}]'
        fixed_elim = (f'[exists-intrinsic-equal "Erlang.erlang" "++" {obs} "full" {source} '
                      f'[{p} {suffix}] {fixed_result} {obtain} [hypothesis] '
                      f'[and-left {rest} [hypothesis]] {fixed_next}]')
        fixed_proof = f'[with-aux {assoc} {assoc_proof} [intro [intro [intro [intro [intro [intro {fixed_elim}]]]]]]]'
        fixed_theorem = impl(len_p, impl(len_rear, impl(len_suffix,
                        impl(rev_back, impl(right_append, impl(known_front, fixed_goal))))))
        fixed_refs = refs[:-1] + ' ["source" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {fixed_refs} [] {fixed_theorem} {fixed_proof})', 'true')
        wrong_fixed = fixed_theorem.replace(append(p, right, v("output_whole")),
                                            append(right, p, v("output_whole")))
        self.assertNotEqual(wrong_fixed, fixed_theorem)
        self.check(f'(sj.check-context {fs} [validated-calls] {fixed_refs} [] {wrong_fixed} {fixed_proof})', 'false')

        # In the front-interior clause OTP keeps the first item in the left
        # front and puts the remaining moved prefix in its reversed rear.
        # Connect that actual split result to the public claim.
        head, reversed_prefix = v("first"), v("moved_reverse")
        nil, one = '[ev-nil]', '[ev-int "1"]'
        index = f'[ev-add {n} {one}]'
        original = queue(rear, cons(head, source))
        left, right_queue = queue(reversed_prefix, cons(head, nil)), queue(rear, suffix)
        split_result = f'[ev-tuple [{left} {right_queue}]]'
        split = f'[returns "Erlang.queue" "split" [{index} {original}] {split_result}]'
        worker = (f'[returns "Erlang.queue" "split_f1_to_r2" '
                  f'[{n} {rear} {source} {nil} {cons(head, nil)}] {split_result}]')
        moved = reverse(p, nil, reversed_prefix)
        recovered = reverse(reversed_prefix, nil, p)
        left_list = to_list(left, cons(head, p))
        source_result = to_list(queue(rear, source), whole)
        source_append = append(source, back, whole)
        right_result = to_list(right_queue, right)
        old_order = append(p, right, whole)
        goal = (f'[returns "Elixir.QueueProofsTest" "split_preserves_ordered_partition:ensures" '
                f'[{index} {original}] [ev-atom "true"]]')
        append_facts = and_(source_append, old_order)
        append_proof = f'[and-right {right_result} [and-right {source_result} [hypothesis]]]'
        reverse_length = '[reverse-empty-length ' + p + ' [hypothesis] [hypothesis]]'
        caller = (
            f'[with-list-length "moved_reverse" {n} {reverse_length} '
            f'[with-append-length {p} {suffix} "source" {n} {v("ns")} '
            f'[hypothesis] [hypothesis] [hypothesis] '
            f'[with-list-length "rear" {v("nr")} [hypothesis] '
            f'[with-list-length "rest_witness" {v("ns")} [hypothesis] '
            f'[with-fact {split} [with-fact {worker} [hypothesis] [evaluate-known]] '
            f'[with-fact {recovered} [reverse-empty-involution [hypothesis]] '
            f'[with-fact {left_list} [evaluate-known] '
            f'[with-fact {right_result} [and-left {append_facts} [and-right {source_result} [hypothesis]]] '
            f'[with-fact {old_order} [and-right {source_append} {append_proof}] '
            f'[with-fact {source_append} [and-left {old_order} {append_proof}] '
            f'[with-fact {rev_back} [hypothesis] '
            '[evaluate-known]]]]]]]]]]]]'
        )
        caller = f'[exists-elim {fixed_goal} "whole" {fixed_elim} {caller}]'
        # Eliminate the actual front worker's three witnesses rather than
        # postulating its decomposition at the caller.
        worker_theorem, worker_proof, _, decomposition = (
            split_decomposition.QueueSplitDecomposition.decomposition("front"))
        decomposition_result = decomposition(source, n, v("ns"), rear, nil, cons(head, nil))
        suffix_goal = decomposition_result.removeprefix('[exists "prefix" ')[:-1]
        suffix_goal = suffix_goal.replace(v("prefix"), p)
        reverse_goal = suffix_goal.removeprefix('[exists "suffix" ')[:-1]
        worker_facts = [len_p, len_suffix, known_front, moved, worker]
        derived_caller = caller
        projections = {}
        for i, fact in reversed(list(enumerate(worker_facts))):
            projection = '[hypothesis]'
            for earlier in worker_facts[:i]:
                projection = f'[and-right {earlier} {projection}]'
            if i < len(worker_facts) - 1:
                rest_claim = worker_facts[-1]
                for later in reversed(worker_facts[i + 1:-1]):
                    rest_claim = and_(later, rest_claim)
                projection = f'[and-left {rest_claim} {projection}]'
            projections[fact] = projection
            derived_caller = f'[apply {fact} [intro {derived_caller}] {projection}]'
        def list_call_total(call, *, reverse_mode=False):
            def quantified(xs):
                result = ex("out", call(xs, v("tail_arg"), v("out")))
                body = impl(length(xs, v("size")), result)
                return all_("tail_arg", f'[forall-integer "size" {body}]')

            def intro(body):
                return f'[forall-intro "acc" [forall-integer-intro "m" [intro {body}]]]'

            acc = v("acc")
            tail_out = v("tail_out")
            recursive_acc = cons(h, acc) if reverse_mode else acc
            output = tail_out if reverse_mode else cons(h, tail_out)
            recursive_goal = ex("out", call(t, recursive_acc, v("out")))
            tail_length = length(t, prev)
            specialize = (f'[forall-elim-many {quantified(t)} '
                          f'[{recursive_acc} {prev}] [hypothesis]]')
            tail_proof = (f'[apply {tail_length} {specialize} '
                          f'[length-cons-tail {h} [normalize-return [hypothesis]]]]')
            step = (f'[exists-elim {recursive_goal} "tail_out" {tail_proof} '
                    f'[exists-intro {output} [with-fact {call(t, recursive_acc, tail_out)} '
                    '[hypothesis] [evaluate-known]]]]')
            base = intro(f'[exists-intro {acc} [evaluate-known]]')
            other = intro(f'[length-nonlist-contradiction "xs" {size} [hypothesis]]')
            return all_("xs", quantified(v("xs"))), f'[induct-list "h" "t" {base} {intro(step)} {other}]'

        app_total, app_proof = list_call_total(append)
        rev_total, rev_proof = list_call_total(reverse, reverse_mode=True)
        derived_caller = (f'[exists-elim {ex("out", append(suffix, back, v("out")))} "right_witness" '
                          f'[apply {len_suffix} [forall-elim-many {app_total} '
                          f'[{suffix} {back} {v("ns")}] [hypothesis]] {projections[len_suffix]}] '
                          f'{derived_caller}]')
        worker_length = length(source, f'[ev-add {n} {v("ns")}]')
        instantiate = (f'[forall-elim-many {worker_theorem} '
                       f'[{source} {n} {v("ns")} {rear} {nil} {cons(head, nil)}] [hypothesis]]')
        derived_caller = (
            f'[exists-elim {decomposition_result} "p" '
            f'[apply {worker_length} {instantiate} [hypothesis]] '
            f'[exists-elim {suffix_goal} "rest_witness" [hypothesis] '
            f'[exists-elim {reverse_goal.replace(v("suffix"), suffix)} '
            f'"moved_reverse" [hypothesis] {derived_caller}]]]'
        )
        premises = [len_p, len_rear, len_suffix, rev_back, right_append, known_front, moved, worker]
        statement = goal
        for premise in reversed(premises):
            statement = impl(premise, statement)
            caller = f'[intro {caller}]'
        caller = f'[with-aux {assoc} {assoc_proof} {caller}]'
        caller_refs = (fixed_refs[:-1] + ' ["first" bound] ["moved_reverse" bound]'
                       ' [integer-bound "n" "0" at-least] [integer-bound "ns" "1" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {caller_refs} [] {statement} {caller})', 'true')
        front_length = length(cons(head, source), f'[ev-add [ev-add {n} {v("ns")}] {one}]')
        composed = impl(front_length, impl(len_rear, goal))
        rear_reverse = ex("out", reverse(rear, nil, v("out")))
        rear_specialize = f'[forall-elim-many {rev_total} [{rear} {nil} {v("nr")}] [hypothesis]]'
        derived_caller = (f'[exists-elim {rear_reverse} "back" '
                          f'[apply {len_rear} {rear_specialize} [hypothesis]] {derived_caller}]')
        derived_caller = (f'[apply {worker_length} [intro {derived_caller}] '
                          f'[length-cons-tail {head} [normalize-return [hypothesis]]]]')
        def with_worker_theorems(body):
            return (f'[with-aux {assoc} {assoc_proof} [with-aux {worker_theorem} {worker_proof} '
                    f'[with-aux {app_total} {app_proof} [with-aux {rev_total} {rev_proof} {body}]]]]')

        composed_proof = with_worker_theorems(f'[intro [intro {derived_caller}]]')
        composed_refs = ('[["source" bound] ["rear" bound] ["first" bound] '
                         '["n" integer] ["ns" integer] ["nr" integer] '
                         '[integer-bound "n" "0" at-least] [integer-bound "ns" "1" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {composed_refs} [] {composed} {composed_proof})', 'true')
        # Project the exact original guard before obtaining rear length.
        # The remaining front length equation characterizes this branch.
        proper = lambda xs: f'[returns "Elixir.QueueProofsTest" "proper_list" [{xs}] [ev-atom "true"]]'
        requirement = (f'[returns "Elixir.QueueProofsTest" "split_preserves_ordered_partition:requires" '
                       f'[{index} {original}] [ev-atom "true"]]')
        valid = f'[returns "Elixir.QueueProofsTest" "valid_queue" [{original}] [ev-atom "true"]]'
        valid_proof = f'[andalso-path ["left" "right"] {requirement} [hypothesis]]'
        proper_rear = f'[andalso-part "left" {valid} {valid_proof}]'
        length_result = lambda xs: '[exists "count" ' + length(xs, v("count")) + ']'
        length_body = lambda xs: impl(proper(xs), length_result(xs))
        length_total = all_("xs", length_body(v("xs")))
        tail_length_proof = f'[apply {proper(t)} [hypothesis] [list-predicate-tail]]'
        length_step = (f'[intro [exists-elim {length_result(t)} "tail_count" {tail_length_proof} '
                       f'[with-length-result {t} "tail_count" [hypothesis] '
                       '[with-list-length "t" [ev-var "tail_count"] [hypothesis] '
                       '[exists-intro [ev-add [ev-var "tail_count"] [ev-int "1"]] '
                       '[normalize-return [evaluate-known]]]]]]]')
        length_proof = (f'[induct-list "h" "t" [intro [exists-intro [ev-int "0"] [evaluate-known]]] '
                        f'{length_step} [vacuous]]')
        rear_size_proof = (f'[apply {proper(rear)} [forall-elim {length_total} {rear} [hypothesis]] '
                           f'{proper_rear}]')
        guarded = impl(requirement, impl(front_length, goal))
        guarded_proof = (f'[with-aux {length_total} {length_proof} '
                         + with_worker_theorems(
                             f'[intro [intro [exists-elim {length_result(rear)} "nr" {rear_size_proof} '
                             f'[with-length-result {rear} "nr" [hypothesis] {derived_caller}]]]]')
                         + ']')
        guarded_refs = composed_refs.replace(' ["nr" integer]', '')
        self.check(f'(sj.check-context {fs} [validated-calls] {guarded_refs} [] {guarded} {guarded_proof})', 'true')

        front = cons(head, source)
        measured = length(front, v("front_count"))
        interior = f'[returns "Erlang.erlang" "<" [{index} {v("front_count")}] [ev-atom "true"]]'
        spare = f'[ev-add {v("front_count")} [ev-neg {index}]]'
        # Instantiate the remaining branch equation at the actual difference
        # between the measured front length and the public index.
        interior_proof = (f'[apply {front_length} [intro {derived_caller}] '
                          '[normalize-return [hypothesis]]]')
        interior_proof = interior_proof.replace(v("ns"), spare)
        split_proof = (f'[cases-integer-expression-relation {index} {v("front_count")} '
                       f'[intro {interior_proof}] [vacuous]]')
        measured_rear_body = (f'[exists-elim {length_result(rear)} "nr" {rear_size_proof} '
                              f'[with-length-result {rear} "nr" [hypothesis] {split_proof}]]')
        measured_body = f'[with-length-result {front} "front_count" [hypothesis] {measured_rear_body}]'
        measured_proof = (f'[with-aux {length_total} {length_proof} '
                          + with_worker_theorems(f'[intro [intro {measured_body}]]') + ']')
        measured_proof_at_front = measured_proof.replace(measured_body, measured_rear_body)
        measured_goal = impl(requirement, impl(measured, impl(interior, goal)))
        measured_refs = ('[["source" bound] ["rear" bound] ["first" bound] '
                         '["n" integer] ["front_count" bound] [integer-bound "n" "0" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {measured_refs} [] {measured_goal} {measured_proof})', 'true')
        proper_front = f'[andalso-part "right" {valid} {valid_proof}]'
        front_size_proof = (f'[apply {proper(front)} [forall-elim {length_total} {front} [hypothesis]] '
                            f'{proper_front}]')
        branch = ex("measured_size", and_(
            length(front, v("measured_size")),
            impl(interior.replace(v("front_count"), v("measured_size")), goal)))
        branch_proof = (f'[with-aux {length_total} {length_proof} ' + with_worker_theorems(
            f'[intro [exists-elim {length_result(front)} "front_count" {front_size_proof} '
            f'[exists-intro {v("front_count")} [and-intro [hypothesis] {measured_body}]]]]') + ']')
        branch_refs = measured_refs.replace(' ["front_count" bound]', '')
        branch_goal = impl(requirement, branch)
        self.check(f'(sj.check-context {fs} [validated-calls] {branch_refs} [] {branch_goal} {branch_proof})', 'true')

        # At the far boundary the actual public split returns the original
        # queue on the left. Positive rear length selects the rear path.
        terminal_index = f'[ev-add {v("nr")} {v("nf")}]'
        front_q = queue(rear, v("front"))
        end_goal = goal.replace(index, terminal_index).replace(original, front_q)
        end_requirement = requirement.replace(index, terminal_index).replace(original, front_q)
        end_front_size = length(v("front"), v("nf"))
        end_reverse = ex("out", reverse(rear, nil, v("out")))
        items = v("end_items")
        end_append = ex("out", append(v("front"), back, v("out")))
        end_append_specialize = (f'[forall-elim-many {app_total} '
                                 f'[{v("front")} {back} {v("nf")}] [hypothesis]]')
        end_to_list = to_list(front_q, items)
        end_proof = (f'[with-list-length "front" {v("nf")} [hypothesis] '
                     f'[with-list-length "rear" {v("nr")} [hypothesis] '
                     f'[exists-elim {end_reverse} "back" '
                     f'[apply {len_rear} {rear_specialize} [hypothesis]] '
                     f'[exists-elim {end_append} "end_items" '
                     f'[apply {end_front_size} {end_append_specialize} [hypothesis]] '
                     f'[with-fact {end_to_list} '
                     f'[with-fact {rev_back} [hypothesis] '
                     f'[with-fact {append(v("front"), back, items)} [hypothesis] [evaluate-known]]] '
                     f'[with-append-length {v("front")} {back} "end_items" {v("nf")} {v("nr")} '
                     f'[hypothesis] [reverse-empty-length {rear} [hypothesis] [hypothesis]] [hypothesis] '
                     '[evaluate-known]]]]]]]')
        ending = impl(end_requirement, impl(end_front_size, impl(len_rear, end_goal)))
        ending_proof = (f'[with-aux {app_total} {app_proof} [with-aux {rev_total} {rev_proof} '
                        f'[intro [intro [intro {end_proof}]]]]]')
        end_refs = ('[["rear" bound] ["front" bound] ["nf" integer] ["nr" integer]'
                    ' [integer-bound "nf" "0" at-least] [integer-bound "nr" "1" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {end_refs} [] {ending} {ending_proof})', 'true')

        # The two length bounds imply equality at the endpoint. Substitute
        # the resulting index in the actual translated expectation.
        endpoint_index = v("endpoint_index")
        endpoint_claim = end_goal.replace(terminal_index, endpoint_index)
        endpoint_refs = end_refs[:-1] + ' ["endpoint_index" integer]]'
        endpoint_lower = f'[returns "Erlang.erlang" ">=" [{endpoint_index} {terminal_index}] [ev-atom "true"]]'
        endpoint_upper = f'[returns "Erlang.erlang" "=<" [{endpoint_index} {terminal_index}] [ev-atom "true"]]'
        endpoint_finish = f'[rewrite-integer "endpoint_index" {terminal_index} [evaluate-known] {end_proof}]'
        endpoint_finish = (f'[cases-integer-expression-relation {terminal_index} {endpoint_index} '
                           f'[vacuous] [intro [cases-integer-expression-relation {endpoint_index} {terminal_index} '
                           f'[vacuous] [intro {endpoint_finish}]]]]')
        endpoint_comparison = impl(end_front_size, impl(len_rear, impl(endpoint_upper, impl(endpoint_lower, endpoint_claim))))
        endpoint_comparison_proof = (f'[with-aux {app_total} {app_proof} [with-aux {rev_total} {rev_proof} '
                                     f'[intro [intro {endpoint_finish}]]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {endpoint_refs} [] '
                   f'{endpoint_comparison} {endpoint_comparison_proof})', 'true')
        endpoint_req = end_requirement.replace(terminal_index, endpoint_index)
        total_length = f'[returns "Erlang.queue" "len" [{front_q}] {terminal_index}]'
        guard_upper = (f'[returns "Erlang.erlang" "=<" [{endpoint_index} {terminal_index}] [ev-atom "true"]]')
        upper_proof = (f'[andalso-right-bind {endpoint_req} [hypothesis] '
                       f'{total_length} [with-list-length "front" {v("nf")} [hypothesis] '
                       f'[with-list-length "rear" {v("nr")} [hypothesis] [evaluate-known]]]]')
        guard_claim = impl(endpoint_req, impl(end_front_size, impl(len_rear, guard_upper)))
        guard_proof = f'[intro [intro [intro {upper_proof}]]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {endpoint_refs} [] '
                   f'{guard_claim} {guard_proof})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] {endpoint_refs} [] '
                   f'{guard_claim.replace(guard_upper, endpoint_lower)} {guard_proof})', 'false')
        guarded_endpoint = impl(endpoint_req, impl(end_front_size, impl(len_rear, impl(endpoint_lower, endpoint_claim))))
        endpoint_body = (f'[apply {endpoint_lower} '
                         f'[apply {guard_upper} [apply {len_rear} '
                         f'[apply {end_front_size} [hypothesis] [hypothesis]] [hypothesis]] '
                         f'{upper_proof}] [hypothesis]]')
        guarded_endpoint_proof = (f'[with-scoped-aux {endpoint_comparison} {endpoint_comparison_proof} '
                                  f'[intro [intro [intro [intro {endpoint_body}]]]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {endpoint_refs} [] '
                   f'{guarded_endpoint} {guarded_endpoint_proof})', 'true')

        positive_rear = f'[returns "Erlang.erlang" ">=" [{v("nr")} {one}] [ev-atom "true"]]'
        endpoint_interval = impl(positive_rear, impl(endpoint_lower, endpoint_claim))
        endpoint_witnesses = ex("front_count", ex("rear_count", and_(
            end_front_size, and_(len_rear, endpoint_interval))))
        endpoint_witnesses = endpoint_witnesses.replace(v("nf"), v("front_count")).replace(v("nr"), v("rear_count"))
        endpoint_witness_proof = (
            f'[exists-intro {v("nf")} [exists-intro {v("nr")} '
            f'[and-intro [hypothesis] [and-intro [hypothesis] '
            '[cases-integer-bound "nr" "1" [vacuous] '
            f'[intro [apply {len_rear} [apply {end_front_size} [apply {endpoint_req} '
            f'{guarded_endpoint_proof} [hypothesis]] [hypothesis]] [hypothesis]]]]]]]]')
        for items, side, name in ((rear, "left", "nr"), (v("front"), "right", "nf")):
            valid_queue = valid.replace(original, front_q)
            proper_items = (f'[andalso-part "{side}" {valid_queue} '
                            f'[andalso-path ["left" "right"] {endpoint_req} [hypothesis]]]')
            obtain_length = (f'[apply {proper(items)} '
                             f'[forall-elim {length_total} {items} [hypothesis]] {proper_items}]')
            endpoint_witness_proof = (
                f'[exists-elim {length_result(items)} "{name}" {obtain_length} '
                f'[with-length-result {items} "{name}" [hypothesis] {endpoint_witness_proof}]]')
        endpoint_witness_proof = f'[with-aux {length_total} {length_proof} [intro {endpoint_witness_proof}]]'
        endpoint_input_refs = '[["rear" bound] ["front" bound] ["endpoint_index" integer]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {endpoint_input_refs} [] '
                   f'{impl(endpoint_req, endpoint_witnesses)} {endpoint_witness_proof})', 'true')
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        contract = next(node for file in files if file["module"] == "Elixir.QueueProofsTest"
                        for node in file["contents"] if node["name"] == "split_contract")
        pending = [contract["body"]]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                if (node.get("kind"), node.get("name")) == ("remote_call", "++"):
                    node["args"].reverse()
                    break
                pending.extend(node.values())
            elif isinstance(node, list):
                pending.extend(node)
        else:
            self.fail("original split contract no longer appends its two results")
        mutated = '[' + ' '.join(map(fixture.data, files)) + ']'
        self.check(f'(sj.check-context {mutated} [validated-calls] {caller_refs} [] {statement} {caller})', 'false')
        self.check(f'(sj.check-context {mutated} [validated-calls] {composed_refs} [] {composed} {composed_proof})', 'false')
        self.check(f'(sj.check-context {mutated} [validated-calls] {guarded_refs} [] {guarded} {guarded_proof})', 'false')
        self.check(f'(sj.check-context {mutated} [validated-calls] {measured_refs} [] {measured_goal} {measured_proof})', 'false')
        self.check(f'(sj.check-context {mutated} [validated-calls] {branch_refs} [] {branch_goal} {branch_proof})', 'false')
        # At the endpoint the right list is empty, so swapping it is not a
        # false mutation. Change the index in the length observation instead.
        wrong_end = end_goal.replace(terminal_index, f'[ev-add {terminal_index} {one}]')
        wrong_ending = impl(end_requirement, impl(end_front_size, impl(len_rear, wrong_end)))
        self.check(f'(sj.check-context {fs} [validated-calls] {end_refs} [] {wrong_ending} {ending_proof})', 'false')

        # After removing the first rear cell, the worker splits the tail as
        # prefix ++ suffix. Its right queue keeps that cell in the rear.
        before, after = v("before"), v("after")
        rev_before, rev_after, rev_tail = map(v, ("rev_before", "rev_after", "rev_tail"))
        full_rear = cons(head, source)
        rear_queue = queue(full_rear, v("front"))
        rear_index = f'[ev-add {v("ns")} {v("nf")}]'
        rear_left = queue(after, v("front"))
        rear_right = queue(cons(head, nil), v("right_front"))
        rear_pair = queue(rear_left, rear_right)
        rear_worker = (f'[returns "Erlang.queue" "split_r1_to_f2" '
                       f'[{n} {source} {v("front")} {cons(head, nil)} {nil}] {rear_pair}]')
        rear_split = f'[returns "Erlang.queue" "split" [{rear_index} {rear_queue}] {rear_pair}]'
        rear_claim = goal.replace(index, rear_index).replace(original, rear_queue)
        rear_total = length(full_rear, f'[ev-add [ev-add {n} {v("ns")}] {one}]')
        after_length = length(after, v("ns"))
        tail_append = append(rev_after, rev_before, rev_tail)
        reverse_full = reverse(source, cons(head, nil), v("rear_reversed"))
        right_items = v("right_items")
        reverse_prefix = reverse(before, nil, v("right_front"))
        reverse_onto_head = reverse(before, cons(head, nil), right_items)
        right_append = append(v("right_front"), cons(head, nil), right_items)
        rear_order = append(v("left_items"), right_items, v("all_items"))
        front_length_fact = length(v("front"), v("nf"))
        left_append = append(v("front"), rev_after, v("left_items"))
        all_append = append(v("front"), v("rear_reversed"), v("all_items"))
        segment = append(before, after, source)
        pre, suf, whole_rev = reverse(before, nil, rev_before), reverse(after, nil, rev_after), reverse(source, nil, rev_tail)
        # Start with the exact symbolic native calls and their decomposition
        # witnesses. The induction discharging them is separate.
        rr_body = (
            f'[with-list-length "source" [ev-add {n} {v("ns")}] '
            f'[length-cons-tail {head} [normalize-return [hypothesis]]] '
            f'[with-list-length "front" {v("nf")} [hypothesis] '
            f'[with-list-length "after" {v("ns")} [hypothesis] '
            f'[with-list-length "right_front" {n} [hypothesis] '
            f'[with-append-length {before} {after} "source" {n} {v("ns")} '
            f'[hypothesis] [hypothesis] [hypothesis] '
            f'[with-fact {rear_split} [with-fact {rear_worker} [hypothesis] [evaluate-known]] '
            f'[with-fact {reverse_full} [hypothesis] '
            f'[with-fact {tail_append} [reverse-append-order {before} {after} {source} '
            '[hypothesis] [hypothesis] [hypothesis] [hypothesis]] '
            f'[with-fact {suf} [hypothesis] '
            f'[with-fact {left_append} [hypothesis] '
            f'[with-fact {all_append} [hypothesis] '
            f'[with-fact {right_append} [reverse-single-tail {before} [hypothesis] [hypothesis]] '
            f'[with-fact {rear_order} [hypothesis] [evaluate-known]]]]]]]]]]]]]]'
        )
        rr_goal = rear_claim
        for premise in reversed([front_length_fact, rear_total, after_length, length(v("right_front"), n),
                                 length(before, n), segment, rear_worker, reverse_full, pre, suf, whole_rev,
                                 left_append, all_append, reverse_prefix, reverse_onto_head, rear_order]):
            rr_goal = impl(premise, rr_goal)
            rr_body = f'[intro {rr_body}]'
        rr_refs = ('[["front" bound] ["first" bound] ["source" bound] ["before" bound] ["after" bound]'
                   ' ["rev_before" bound] ["rev_after" bound] ["rev_tail" bound] ["right_front" bound]'
                   ' ["rear_reversed" bound] ["left_items" bound] ["all_items" bound] ["right_items" bound]'
                   ' ["n" integer] ["ns" integer] ["nf" integer]'
                   ' [integer-bound "n" "0" at-least] [integer-bound "ns" "1" at-least]'
                   ' [integer-bound "nf" "0" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {rr_refs} [] {rr_goal} {rr_body})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {rr_refs} [] {rr_goal} {rr_body})', 'false')

        # The rear worker supplies the cut. Reversing the cut in append
        # order and associating with the front constructs all three list
        # observations used by the public expectation.
        rear_thm, rear_proof, _, rear_decomposition = (
            split_decomposition.QueueSplitDecomposition.decomposition("rear"))
        rear_source_size = length(source, f'[ev-add {n} {v("ns")}]')
        rear_args = (source, n, v("ns"), v("front"), nil, cons(head, nil))
        cut = rear_decomposition(*rear_args)
        cut_suffix = cut.removeprefix('[exists "prefix" ')[:-1].replace(v("prefix"), before)
        cut_rev = cut_suffix.removeprefix('[exists "suffix" ')[:-1].replace(v("suffix"), after)
        rear_cut_facts = [length(before, n), after_length, segment, reverse_prefix, rear_worker]
        joined_rear = append(rev_after, right_items, v("rear_reversed"))
        rear_observation = observation(v("front"), rev_after, right_items, v("rear_reversed"))
        # The association theorem supplies the actual append results.
        intermediate = ex("result", and_(rear_order.replace(v("all_items"), v("result")),
                                        all_append.replace(v("all_items"), v("result"))))
        finish = '[evaluate-known]'
        for fact, fact_proof in reversed((
            (rear_split, f'[with-fact {rear_worker} [hypothesis] [evaluate-known]]'),
            (reverse_full, '[hypothesis]'),
            (suf, '[hypothesis]'),
            (right_append, f'[reverse-single-tail {before} [hypothesis] [hypothesis]]'),
            (left_append, '[and-left ' + intermediate + ' [hypothesis]]'),
            (all_append, f'[and-right {rear_order} [hypothesis]]'),
            (rear_order, f'[and-left {all_append} [hypothesis]]'),
        )):
            finish = f'[with-fact {fact} {fact_proof} {finish}]'
        finish = (f'[with-list-length "after" {v("ns")} [hypothesis] '
                  f'[with-list-length "right_front" {n} '
                  f'[reverse-empty-length {before} [hypothesis] [hypothesis]] {finish}]]')
        finish = (f'[exists-elim {intermediate} "all_items" '
                  f'[and-right {left_append} [hypothesis]] {finish}]')
        rear_assoc = (f'[forall-elim-many {assoc} '
                      f'[{v("front")} {rev_after} {right_items} {v("rear_reversed")} {v("nf")}] [hypothesis]]')
        joined_proof = (f'[reverse-append-tail {before} {after} {source} {cons(head, nil)} '
                        '[hypothesis] [hypothesis] [hypothesis] [hypothesis]]')
        finish = (f'[exists-elim {rear_observation} "left_items" '
                  f'[apply {joined_rear} [apply {front_length_fact} {rear_assoc} [hypothesis]] '
                  f'{joined_proof}] {finish}]')
        for items, count, name, accumulator in reversed((
            (source, f'[ev-add {n} {v("ns")}]', "rear_reversed", cons(head, nil)),
            (after, v("ns"), "rev_after", nil),
            (before, n, "right_items", cons(head, nil)),
        )):
            result = ex("out", reverse(items, accumulator, v("out")))
            measure = length(items, count)
            instance = f'[forall-elim-many {rev_total} [{items} {accumulator} {count}] [hypothesis]]'
            finish = f'[exists-elim {result} "{name}" [apply {measure} {instance} [hypothesis]] {finish}]'
        rest = rear_worker
        for i in reversed(range(len(rear_cut_facts))):
            fact = rear_cut_facts[i]
            projection = '[hypothesis]'
            for earlier in rear_cut_facts[:i]:
                projection = f'[and-right {earlier} {projection}]'
            if i < len(rear_cut_facts) - 1:
                projection = f'[and-left {rest} {projection}]'
                rest = and_(fact, rest)
            finish = f'[apply {fact} [intro {finish}] {projection}]'
        specialize_cut = f'[forall-elim-many {rear_thm} [{" ".join(rear_args)}] [hypothesis]]'
        finish = (f'[exists-elim {cut} "before" [apply {rear_source_size} {specialize_cut} [hypothesis]] '
                  f'[exists-elim {cut_suffix} "after" [hypothesis] '
                  f'[exists-elim {cut_rev} "right_front" [hypothesis] {finish}]]]')
        finish = (f'[with-list-length "source" [ev-add {n} {v("ns")}] [hypothesis] '
                  f'[with-list-length "front" {v("nf")} [hypothesis] {finish}]]')
        finish = (f'[apply {rear_source_size} [intro {finish}] '
                  f'[length-cons-tail {head} [normalize-return [hypothesis]]]]')
        rear_composed = impl(rear_total, impl(front_length_fact, rear_claim))
        rear_composed_proof = (f'[with-aux {rear_thm} {rear_proof} [with-aux {rev_total} {rev_proof} '
                               f'[with-aux {assoc} {assoc_proof} [intro [intro {finish}]]]]]')
        rear_composed_refs = ('[["front" bound] ["first" bound] ["source" bound] '
                              '["n" integer] ["ns" integer] ["nf" integer] '
                              '[integer-bound "n" "0" at-least] [integer-bound "ns" "1" at-least] '
                              '[integer-bound "nf" "0" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {rear_composed_refs} [] '
                   f'{rear_composed} {rear_composed_proof})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {rear_composed_refs} [] '
                   f'{rear_composed} {rear_composed_proof})', 'false')

        # Express the cut using the original index and the two public
        # lengths, rather than assuming a decomposed rear length.
        public_index = f'[ev-add {v("index_before")} {one}]'
        rear_count, front_count = map(v, ("measured_rear", "measured_front"))
        remaining = f'[ev-add {public_index} [ev-neg {front_count}]]'
        moved = f'[ev-add [ev-add {rear_count} [ev-neg {remaining}]] [ev-int "-1"]]'
        total_count = f'[ev-add {rear_count} {front_count}]'
        after_front = f'[returns "Erlang.erlang" "<" [{front_count} {public_index}] [ev-atom "true"]]'
        before_end = f'[returns "Erlang.erlang" "<" [{public_index} {total_count}] [ev-atom "true"]]'
        public_claim = rear_claim.replace(rear_index, public_index)
        def measured_values(value):
            return value.replace(v("ns"), remaining).replace(n, moved).replace(v("nf"), front_count)

        derived = measured_values(finish).replace(measured_values(rear_thm), rear_thm)
        derived = derived.replace(measured_values(rear_split), rear_split.replace(rear_index, public_index))
        derived = (f'[cases-integer-expression-relation {front_count} {public_index} '
                   f'[intro [cases-integer-expression-relation {public_index} {total_count} '
                   f'[intro {derived}] [vacuous]]] [vacuous]]')
        measured_rear = length(full_rear, rear_count)
        measured_front = length(v("front"), front_count)
        measured_goal = impl(measured_rear, impl(measured_front, impl(after_front, impl(before_end, public_claim))))
        measured_proof = (f'[with-aux {rear_thm} {rear_proof} [with-aux {rev_total} {rev_proof} '
                          f'[with-aux {assoc} {assoc_proof} [intro [intro {derived}]]]]]')
        measured_refs = ('[["front" bound] ["first" bound] ["source" bound] '
                         '["index_before" integer] ["measured_rear" integer] ["measured_front" integer] '
                         '[integer-bound "index_before" "0" at-least] '
                         '[integer-bound "measured_rear" "0" at-least] '
                         '[integer-bound "measured_front" "0" at-least]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {measured_refs} [] {measured_goal} {measured_proof})', 'true')

        public_requirement = requirement.replace(index, public_index).replace(original, rear_queue)
        public_valid = valid.replace(original, rear_queue)
        interval = impl(after_front, impl(before_end, public_claim))
        measure_branch = ex("rear_length", ex("front_length", and_(
            length(full_rear, v("rear_length")),
            and_(length(v("front"), v("front_length")),
                 interval.replace(rear_count, v("rear_length")).replace(front_count, v("front_length"))))))
        branch_result = (f'[exists-intro {rear_count} [exists-intro {front_count} '
                         f'[and-intro [hypothesis] [and-intro [hypothesis] {derived}]]]]')
        for items, name, side in reversed((
            (full_rear, "measured_rear", "left"), (v("front"), "measured_front", "right"),
        )):
            valid_part = (f'[andalso-part "{side}" {public_valid} '
                          f'[andalso-path ["left" "right"] {public_requirement} [hypothesis]]]')
            measure_items = (f'[apply {proper(items)} '
                             f'[forall-elim {length_total} {items} [hypothesis]] {valid_part}]')
            branch_result = (f'[exists-elim {length_result(items)} "{name}" {measure_items} '
                             f'[with-length-result {items} "{name}" [hypothesis] {branch_result}]]')
        public_rear_proof = (f'[with-aux {length_total} {length_proof} '
                             f'[with-aux {rear_thm} {rear_proof} [with-aux {rev_total} {rev_proof} '
                             f'[with-aux {assoc} {assoc_proof} [intro {branch_result}]]]]]')
        public_rear_refs = ('[["front" bound] ["first" bound] ["source" bound] '
                            '["index_before" integer] [integer-bound "index_before" "0" at-least]]')
        public_rear_claim = impl(public_requirement, measure_branch)
        self.check(f'(sj.check-context {fs} [validated-calls] {public_rear_refs} [] '
                   f'{public_rear_claim} {public_rear_proof})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {public_rear_refs} [] '
                   f'{public_rear_claim} {public_rear_proof})', 'false')

        # Use the same measured lengths for the two N > length(front)
        # paths. At and beyond the total, the original guard forces N to
        # equal the total; below it the strict rear worker theorem applies.
        source_count = f'[ev-add {rear_count} [ev-int "-1"]]'
        source_measure = length(source, source_count)
        front_arg = v("front")
        source_reverse = reverse(source, cons(head, nil), v("endpoint_back"))
        end_append_fact = append(front_arg, v("endpoint_back"), v("endpoint_items"))
        ending_body = (
            f'[with-fact {source_reverse} [hypothesis] '
            f'[with-fact {end_append_fact} [hypothesis] '
            f'[with-fact {to_list(rear_queue, v("endpoint_items"))} [evaluate-known] '
            f'[with-append-length {front_arg} {v("endpoint_back")} "endpoint_items" {front_count} {rear_count} '
            f'[hypothesis] [reverse-empty-length {full_rear} [evaluate-known] [hypothesis]] '
            '[hypothesis] [evaluate-known]]]]]')
        endpoint_append = ex("out", append(front_arg, v("endpoint_back"), v("out")))
        append_specialization = (
            f'[forall-elim-many {app_total} [{front_arg} {v("endpoint_back")} {front_count}] [hypothesis]]')
        ending_body = (f'[exists-elim {endpoint_append} "endpoint_items" '
                       f'[apply {measured_front} {append_specialization} [hypothesis]] {ending_body}]')
        endpoint_reverse = ex("out", reverse(source, cons(head, nil), v("out")))
        reverse_specialization = f'[forall-elim-many {rev_total} [{source} {cons(head, nil)} {source_count}] [hypothesis]]'
        ending_body = (f'[exists-elim {endpoint_reverse} "endpoint_back" '
                       f'[apply {source_measure} {reverse_specialization} [hypothesis]] {ending_body}]')
        ending_body = (f'[with-list-length "source" {source_count} [hypothesis] '
                       f'[with-list-length "front" {front_count} [hypothesis] {ending_body}]]')
        ending_body = (f'[apply {source_measure} [intro {ending_body}] '
                       f'[length-cons-tail {head} [normalize-return [hypothesis]]]]')
        ending_body = (f'[cases-integer-bound "measured_rear" "1" '
                       f'[length-cons-below-one {head} {source} {rear_count} [hypothesis]] {ending_body}]')
        upper = f'[returns "Erlang.erlang" "=<" [{public_index} {total_count}] [ev-atom "true"]]'
        total_length = f'[returns "Erlang.queue" "len" [{rear_queue}] {total_count}]'
        derive_upper = (f'[andalso-right-bind {public_requirement} [hypothesis] '
                        f'{total_length} [with-list-length "front" {front_count} [hypothesis] '
                        f'[with-list-length "source" {source_count} '
                        f'[length-cons-tail {head} [normalize-return [hypothesis]]] '
                        '[normalize-return [evaluate-known]]]]]')
        ending_body = (f'[rewrite-integer "index_before" [ev-add {total_count} [ev-int "-1"]] '
                       f'[evaluate-known] {ending_body}]')
        ending_body = (f'[apply {upper} [cases-integer-expression-relation {total_count} {public_index} '
                       f'[vacuous] [intro {ending_body}]] {derive_upper}]')
        rear_interior = (f'[apply {before_end} [apply {after_front} [apply {measured_front} '
                         f'[apply {measured_rear} [hypothesis] [hypothesis]] [hypothesis]] '
                         '[evaluate-known]] [evaluate-known]]')
        above_front = (f'[cases-integer-expression-relation {front_count} {public_index} '
                       f'[intro [cases-integer-expression-relation {public_index} {total_count} '
                       f'{rear_interior} {ending_body}]] [vacuous]]')
        above_front_goal = impl(public_requirement, impl(measured_rear, impl(measured_front, impl(after_front, public_claim))))
        above_front_proof = (f'[with-scoped-aux {measured_goal} {measured_proof} '
                             f'[with-aux {app_total} {app_proof} [with-aux {rev_total} {rev_proof} '
                             f'[intro [intro [intro {above_front}]]]]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {measured_refs} [] '
                   f'{above_front_goal} {above_front_proof})', 'true')

        above_front_witnesses = measure_branch.replace(
            interval.replace(rear_count, v("rear_length")).replace(front_count, v("front_length")),
            impl(after_front, public_claim).replace(front_count, v("front_length")))
        above_front_witness_proof = branch_result.replace(
            derived,
            f'[apply {measured_front} [apply {measured_rear} [apply {public_requirement} '
            f'{above_front_proof} [hypothesis]] [hypothesis]] [hypothesis]]')
        above_front_witness_proof = f'[with-aux {length_total} {length_proof} [intro {above_front_witness_proof}]]'
        above_front_guarded = impl(public_requirement, above_front_witnesses)
        for translated, expected in ((fs, 'true'), (mutated, 'false')):
            self.check(f'(sj.check-context {translated} [validated-calls] {public_rear_refs} [] '
                       f'{above_front_guarded} {above_front_witness_proof})', expected)
        # The endpoint uses the original upper bound. It must not become
        # derivable from the lower comparison alone.
        without_guard = impl(measured_rear, impl(measured_front, impl(after_front, public_claim)))
        without_guard_proof = (f'[with-scoped-aux {measured_goal} {measured_proof} '
                               f'[with-aux {app_total} {app_proof} [with-aux {rev_total} {rev_proof} '
                               f'[intro [intro {above_front}]]]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {measured_refs} [] '
                   f'{without_guard} {without_guard_proof})', 'false')

        # The inline f2r/r2f clauses for up to two cells do not need the
        # remaining unbounded lists:split/2 decomposition.
        for front_count in (1, 2):
            for rear_count in (0, 1, 2):
                def cells(label, count):
                    result = nil
                    for cell in reversed(range(count)):
                        result = cons(v(f"{label}{cell}"), result)
                    return result

                boundary = goal.replace(index, f'[ev-int "{front_count}"]').replace(
                    original, queue(cells("r", rear_count), cells("f", front_count)))
                refs = '[["r0" bound] ["r1" bound] ["f0" bound] ["f1" bound]]'
                with self.subTest(front_count=front_count, rear_count=rear_count):
                    self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {boundary} '
                               '[evaluate-known])', 'true')
                    self.check(f'(sj.check-context {mutated} [validated-calls] {refs} [] {boundary} '
                               '[evaluate-known])', 'false' if rear_count else 'true')

        # The long boundary takes both actual lists:split/2 calls. Keep the
        # first three cells visible so the translated inline short clauses
        # are ruled out even when each remaining tail is opaque.
        def long_list(label):
            tail = v(f"{label}_tail")
            return cons(v(f"{label}0"), cons(v(f"{label}1"), cons(v(f"{label}2"), tail)))

        long_front, long_rear = long_list("front"), long_list("rear")
        front_size = f'[ev-add {v("front_tail_size")} [ev-int "3"]]'
        rear_size = f'[ev-add {v("rear_tail_size")} [ev-int "3"]]'
        half = lambda size: f'[ev-div {size} [ev-int "2"]]'
        front_left, front_right, rear_left, rear_right = map(
            v, ("front_left", "front_right", "rear_left", "rear_right"))
        front_reverse, rear_reverse = v("front_reverse"), v("rear_reverse")
        long_queue = queue(long_rear, long_front)
        long_result = queue(queue(front_reverse, front_left), queue(rear_left, rear_reverse))
        boundary_call = f'[returns "Erlang.queue" "split" [{front_size} {long_queue}] {long_result}]'
        reverse_front_right = reverse(front_right, nil, front_reverse)
        reverse_rear_right = reverse(rear_right, nil, rear_reverse)
        lists_theorem, lists_proof, _, partition = (
            split_decomposition.QueueSplitDecomposition.decomposition("lists"))
        partition_theorem, partition_proof, specialize_partition = (
            split_decomposition.QueueSplitDecomposition.public_lists_partition(lists_theorem, lists_proof, partition))

        def with_partition(items, count, prefix_name, suffix_name, body):
            middle = half(count)
            remaining = f'[ev-add {count} [ev-neg {middle}]]'
            measure = length(items, f'[ev-add {middle} {remaining}]')
            instance = specialize_partition(items, middle, remaining)
            result = instance.removeprefix(f'[implies {measure} ')[:-1]
            suffix_result = result.removeprefix('[exists "prefix_result" ')[:-1]
            suffix_result = suffix_result.replace(v("prefix_result"), v(prefix_name))
            prefix_size = length(v(prefix_name), middle)
            suffix_size = length(v(suffix_name), remaining)
            rejoined = append(v(prefix_name), v(suffix_name), items)
            call = (f'[returns "Erlang.lists" "split" [{middle} {items}] '
                    f'{queue(v(prefix_name), v(suffix_name))}]')
            facts = [prefix_size, suffix_size, rejoined]
            rest = call
            for index in reversed(range(len(facts))):
                fact = facts[index]
                projection = '[hypothesis]'
                for earlier in facts[:index]:
                    projection = f'[and-right {earlier} {projection}]'
                projection = f'[and-left {rest} {projection}]'
                body = f'[apply {fact} [intro {body}] {projection}]'
                rest = and_(fact, rest)
            split_fact = '[hypothesis]'
            for fact in facts:
                split_fact = f'[and-right {fact} {split_fact}]'
            body = f'[with-fact {call} {split_fact} {body}]'
            obtain = (f'[apply {measure} [forall-elim-many {partition_theorem} '
                      f'[{items} {middle} {remaining}] [hypothesis]] '
                      '[normalize-return [evaluate-known]]]')
            return (f'[exists-elim {result} "{prefix_name}" {obtain} '
                    f'[exists-elim {suffix_result} "{suffix_name}" [hypothesis] {body}]]')

        def with_reversal(items, count, name, body, accumulator=nil):
            result = ex("out", reverse(items, accumulator, v("out")))
            measure = length(items, count)
            specialize = f'[forall-elim-many {rev_total} [{items} {accumulator} {count}] [hypothesis]]'
            return f'[exists-elim {result} "{name}" [apply {measure} {specialize} [hypothesis]] {body}]'

        conclusion = goal.replace(index, front_size).replace(original, long_queue)
        front_middle = half(front_size)
        front_remaining = f'[ev-add {front_size} [ev-neg {front_middle}]]'
        rear_middle = half(rear_size)
        rear_remaining = f'[ev-add {rear_size} [ev-neg {rear_middle}]]'
        front_join = append(front_left, front_right, long_front)
        reversed_rear_left, reversed_rear = map(v, ("reversed_rear_left", "reversed_rear"))
        front_inverse = reverse(front_reverse, nil, front_right)
        reverse_rear_left = reverse(rear_left, nil, reversed_rear_left)
        rear_acc = cons(v("rear2"), cons(v("rear1"), cons(v("rear0"), nil)))
        tail_reverse = reverse(v("rear_tail"), rear_acc, reversed_rear)
        ordered_rear = append(rear_reverse, reversed_rear_left, reversed_rear)
        finish = '[evaluate-known]'
        for fact, proof in reversed((
            (boundary_call, '[evaluate-known]'),
            (front_inverse, '[reverse-empty-involution [hypothesis]]'),
            (front_join, '[hypothesis]'),
            (reverse_rear_left, '[hypothesis]'),
            (ordered_rear, f'[reverse-append-order {rear_left} {rear_right} {long_rear} '
                           '[hypothesis] [hypothesis] [hypothesis] [evaluate-known]]'),
        )):
            finish = f'[with-fact {fact} {proof} {finish}]'
        finish = (f'[with-list-length "front_left" {front_middle} [hypothesis] '
                  f'[with-list-length "front_reverse" {front_remaining} '
                  f'[reverse-empty-length {front_right} [hypothesis] [hypothesis]] '
                  f'[with-list-length "rear_left" {rear_middle} [hypothesis] '
                  f'[with-list-length "rear_reverse" {rear_remaining} '
                  f'[reverse-empty-length {rear_right} [hypothesis] [hypothesis]] {finish}]]]]')
        front_tail, front_tail_size = v("front_tail"), v("front_tail_size")
        full_size = length(front_tail, front_tail_size)
        append_result = ex("out", append(front_tail, reversed_rear, v("out")))
        append_instance = f'[forall-elim-many {app_total} [{front_tail} {reversed_rear} {front_tail_size}] [hypothesis]]'
        append_tail = append(front_tail, reversed_rear, v("boundary_items"))
        finish = f'[with-fact {append_tail} [hypothesis] {finish}]'
        finish = (f'[exists-elim {append_result} "boundary_items" '
                  f'[apply {full_size} {append_instance} [evaluate-known]] {finish}]')
        tail_size = v("rear_tail_size")
        tail_measure = length(v("rear_tail"), tail_size)
        finish = f'[with-fact {tail_reverse} [hypothesis] {finish}]'
        finish = with_reversal(v("rear_tail"), tail_size, "reversed_rear", finish, rear_acc)
        finish = f'[apply {tail_measure} [intro {finish}] [evaluate-known]]'
        finish = with_reversal(rear_left, rear_middle, "reversed_rear_left", finish)
        boundary_proof = (f'[with-fact {reverse_front_right} [hypothesis] '
                          f'[with-fact {reverse_rear_right} [hypothesis] {finish}]]')
        for items, count, prefix_name, suffix_name, reversal_name in reversed((
            (long_front, front_size, "front_left", "front_right", "front_reverse"),
            (long_rear, rear_size, "rear_left", "rear_right", "rear_reverse"),
        )):
            remaining = f'[ev-add {count} [ev-neg {half(count)}]]'
            boundary_proof = with_reversal(v(suffix_name), remaining, reversal_name, boundary_proof)
            boundary_proof = with_partition(items, count, prefix_name, suffix_name, boundary_proof)
        long_boundary_body = boundary_proof

        def boundary_aux(body):
            return (f'[with-aux {partition_theorem} {partition_proof} '
                    f'[with-aux {rev_total} {rev_proof} '
                    f'[with-aux {app_total} {app_proof} {body}]]]')

        boundary_proof = boundary_aux(long_boundary_body)
        input_refs = ('[["front0" bound] ["front1" bound] ["front2" bound] ["front_tail" bound] '
                      '["rear0" bound] ["rear1" bound] ["rear2" bound] ["rear_tail" bound] '
                      '["front_tail_size" integer] ["rear_tail_size" integer] '
                      '[integer-bound "front_tail_size" "0" at-least] '
                      '[integer-bound "rear_tail_size" "0" at-least] '
                      f'[list-length "front_tail" {v("front_tail_size")}] '
                      f'[list-length "rear_tail" {v("rear_tail_size")}]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {input_refs} [] {conclusion} {boundary_proof})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {input_refs} [] {conclusion} {boundary_proof})', 'false')

        # The exact guard supplies proper-list witnesses. Measure each opaque
        # tail and recover the boundary index from the measured front.
        boundary_index = v("boundary_index")
        boundary_requirement = requirement.replace(index, boundary_index).replace(original, long_queue)
        boundary_valid = valid.replace(original, long_queue)
        boundary_goal = conclusion.replace(front_size, boundary_index)
        size_scope = '[["boundary_index" integer] '
        size_scope += ' '.join(f'["{side}{cell}" bound]' for side in ("front", "rear") for cell in range(3))
        size_scope += ' ["front_tail" bound] ["rear_tail" bound]]'
        measure = length(long_front, v("front_measure"))
        def with_guarded_tail(side, requirement, valid, body):
            part = "right" if side == "front" else "left"
            tail = v(f"{side}_tail")
            size_name = f"{side}_tail_size"
            tail_proper = (f'[andalso-part "{part}" {valid} '
                           f'[andalso-path ["left" "right"] {requirement} [hypothesis]]]')
            for count in range(3):
                current = tail
                for cell in reversed(range(count, 3)):
                    current = cons(v(f"{side}{cell}"), current)
                tail_proper = f'[apply {proper(current)} [intro [list-predicate-tail]] {tail_proper}]'
            measure_tail = (f'[apply {proper(tail)} [forall-elim {length_total} {tail} [hypothesis]] '
                            f'{tail_proper}]')
            return (f'[exists-elim {length_result(tail)} "{size_name}" {measure_tail} '
                    f'[with-length-result {tail} "{size_name}" [hypothesis] '
                    f'[with-list-length "{side}_tail" {v(size_name)} [hypothesis] {body}]]]')

        guarded_boundary = f'[exists-intro {front_size} [and-intro [evaluate-known] {boundary_proof}]]'
        for side in ("rear", "front"):
            guarded_boundary = with_guarded_tail(side, boundary_requirement, boundary_valid, guarded_boundary)
        guarded_boundary = f'[with-aux {length_total} {length_proof} [intro {guarded_boundary}]]'
        guarded_claim = impl(boundary_requirement, ex("front_measure", and_(
            measure, boundary_goal.replace(boundary_index, v("front_measure")))))
        self.check(f'(sj.check-context {fs} [validated-calls] {size_scope} [] {guarded_claim} {guarded_boundary})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {size_scope} [] {guarded_claim} {guarded_boundary})', 'false')

        def at_front_length(items, count, requirement, valid, long_sides, known_proof):
            body = (f'[rewrite-integer "boundary_index" {count} '
                    f'[length-results-equal {items} [hypothesis] [evaluate-known]] {known_proof}]')
            for side in reversed(long_sides):
                body = with_guarded_tail(side, requirement, valid, body)
            return f'[intro [intro {body}]]'

        boundary_cases = {(3, 3): at_front_length(
            long_front, front_size, boundary_requirement, boundary_valid, ("front", "rear"), long_boundary_body)}

        # Mixed boundaries have just one opaque tail. The short half
        # rebalances entirely by evaluation of the inline OTP clauses.
        for front_count, rear_count in ((1, 3), (2, 3), (3, 0), (3, 1), (3, 2)):
            front_is_long = front_count == 3
            front = long_front if front_is_long else cells("front", front_count)
            rear = cells("rear", rear_count) if front_is_long else long_rear
            count = front_size if front_is_long else f'[ev-int "{front_count}"]'
            mixed_queue = queue(rear, front)
            mixed_goal = goal.replace(index, count).replace(original, mixed_queue)
            tail_side = "front" if front_is_long else "rear"
            tail = v(f"{tail_side}_tail")
            tail_count = v(f"{tail_side}_tail_size")
            finish = '[evaluate-known]'
            if front_is_long:
                # The left queue's list is the original front after reversing
                # the moved suffix back. Its length is the sum of the halves.
                finish = (f'[with-list-length "front_left" {front_middle} [hypothesis] '
                          f'[with-list-length "front_reverse" {front_remaining} '
                          f'[reverse-empty-length {front_right} [hypothesis] [hypothesis]] '
                          f'[with-fact {reverse_front_right} [hypothesis] '
                          f'[with-fact {front_inverse} [reverse-empty-involution [hypothesis]] '
                          f'[with-fact {front_join} [hypothesis] {finish}]]]]]')
                reversed_short_rear = nil
                for cell in range(rear_count):
                    reversed_short_rear = cons(v(f"rear{cell}"), reversed_short_rear)
                # For an empty rear a symbolic front still needs an exact
                # append through its opaque tail, just as for a nonempty rear.
                tail_append = append(tail, reversed_short_rear, v("mixed_items"))
                append_exists = ex("out", append(tail, reversed_short_rear, v("out")))
                tail_measure = length(tail, tail_count)
                instance = (f'[forall-elim-many {app_total} '
                            f'[{tail} {reversed_short_rear} {tail_count}] [hypothesis]]')
                finish = (f'[exists-elim {append_exists} "mixed_items" '
                          f'[apply {tail_measure} {instance} [evaluate-known]] '
                          f'[with-fact {tail_append} [hypothesis] {finish}]]')
                finish = with_reversal(front_right, front_remaining, "front_reverse", finish)
                finish = with_partition(front, front_size, "front_left", "front_right", finish)
            else:
                finish = (f'[with-list-length "rear_left" {rear_middle} [hypothesis] '
                          f'[with-list-length "rear_reverse" {rear_remaining} '
                          f'[reverse-empty-length {rear_right} [hypothesis] [hypothesis]] '
                          f'[with-fact {reverse_rear_right} [hypothesis] '
                          f'[with-fact {reverse_rear_left} [hypothesis] '
                          f'[with-fact {ordered_rear} '
                          f'[reverse-append-order {rear_left} {rear_right} {rear} '
                          f'[hypothesis] [hypothesis] [hypothesis] [evaluate-known]] {finish}]]]]]')
                finish = f'[with-fact {tail_reverse} [hypothesis] {finish}]'
                finish = with_reversal(tail, tail_count, "reversed_rear", finish, rear_acc)
                finish = f'[apply {length(tail, tail_count)} [intro {finish}] [evaluate-known]]'
                finish = with_reversal(rear_left, rear_middle, "reversed_rear_left", finish)
                finish = with_reversal(rear_right, rear_remaining, "rear_reverse", finish)
                finish = with_partition(rear, rear_size, "rear_left", "rear_right", finish)
            mixed_proof = (f'[with-aux {partition_theorem} {partition_proof} '
                           f'[with-aux {rev_total} {rev_proof} '
                           f'[with-aux {app_total} {app_proof} {finish}]]]')
            refs = [f'["{side}{cell}" bound]' for side, size in (
                ("front", front_count), ("rear", rear_count)) for cell in range(size)]
            refs.append(f'["{tail_side}_tail" bound]')
            guard_index = boundary_index if front_is_long else count
            mixed_requirement = requirement.replace(index, guard_index).replace(original, mixed_queue)
            mixed_valid = valid.replace(original, mixed_queue)
            anchored_requirement = requirement.replace(index, boundary_index).replace(original, mixed_queue)
            boundary_cases[front_count, rear_count] = at_front_length(
                front, count, anchored_requirement, mixed_valid, (tail_side,), finish)
            if front_is_long:
                refs.append('["boundary_index" integer]')
                mixed_goal = ex("front_measure", and_(
                    length(front, v("front_measure")), mixed_goal.replace(count, v("front_measure"))))
                mixed_proof = f'[exists-intro {count} [and-intro [evaluate-known] {mixed_proof}]]'
            mixed_proof = with_guarded_tail(tail_side, mixed_requirement, mixed_valid, mixed_proof)
            mixed_proof = f'[with-aux {length_total} {length_proof} [intro {mixed_proof}]]'
            mixed_goal = impl(mixed_requirement, mixed_goal)
            with self.subTest(front_count=front_count, rear_count=rear_count):
                self.check(f'(sj.check-context {fs} [validated-calls] [{" ".join(refs)}] [] '
                           f'{mixed_goal} {mixed_proof})', 'true')
                if rear_count:
                    self.check(f'(sj.check-context {mutated} [validated-calls] [{" ".join(refs)}] [] '
                               f'{mixed_goal} {mixed_proof})', 'false')

        for front_count in (1, 2):
            for rear_count in (0, 1, 2):
                front = cells("front", front_count)
                short_queue = queue(cells("rear", rear_count), front)
                short_guard = requirement.replace(index, boundary_index).replace(original, short_queue)
                boundary_cases[front_count, rear_count] = at_front_length(
                    front, f'[ev-int "{front_count}"]', short_guard, "", (), '[evaluate-known]')

        def list_shapes(side, other_items, finish):
            def split(depth, name):
                if depth == 3:
                    return finish(3)
                head_name = f"{side}{depth}"
                tail_name = f"{side}_rest{depth}" if depth < 2 else f"{side}_tail"
                items = v(name)
                for cell in reversed(range(depth)):
                    items = cons(v(f"{side}{cell}"), items)
                pair = queue(other_items, items) if side == "front" else queue(items, other_items)
                req = requirement.replace(index, boundary_index).replace(original, pair)
                valid_call = valid.replace(original, pair)
                part = "right" if side == "front" else "left"
                projection = (f'[andalso-part "{part}" {valid_call} '
                              f'[andalso-path ["left" "right"] {req} [hypothesis]]]')
                for start in range(depth):
                    current = v(name)
                    for cell in reversed(range(start, depth)):
                        current = cons(v(f"{side}{cell}"), current)
                    projection = f'[apply {proper(current)} [intro [list-predicate-tail]] {projection}]'
                other = f'[intro [apply {proper(v(name))} [vacuous] {projection}]]'
                return (f'[cases-list "{name}" "{head_name}" "{tail_name}" '
                        f'{finish(depth)} {split(depth + 1, tail_name)} {other}]')

            return split(0, side)

        boundary_queue = queue(v("rear"), v("front"))
        boundary_req = requirement.replace(index, boundary_index).replace(original, boundary_queue)
        boundary_ensure = goal.replace(index, boundary_index).replace(original, boundary_queue)
        boundary_measure = length(v("front"), boundary_index)
        composed_boundary = impl(boundary_req, impl(boundary_measure, boundary_ensure))
        # The front-empty case needs only the already checked zero-index
        # branch; at this point the measured length must be zero.
        rear = v("rear")
        zero_finish = (f'[with-fact {reverse(rear, nil, back)} [hypothesis] '
                       f'[with-fact {to_list(queue(rear, nil), back)} [evaluate-known] [evaluate-known]]]')
        zero_reverse = ex("out", reverse(rear, nil, v("out")))
        zero_finish = (f'[exists-elim {zero_reverse} "back" '
                       f'[apply {len_rear} {rear_specialize} [hypothesis]] '
                       f'[with-list-length "rear" {v("nr")} [hypothesis] {zero_finish}]]')
        zero_queue = queue(rear, nil)
        zero_requirement = requirement.replace(index, boundary_index).replace(original, zero_queue)
        zero_rear_proper = (f'[andalso-part "left" {valid.replace(original, zero_queue)} '
                            f'[andalso-path ["left" "right"] {zero_requirement} [hypothesis]]]')
        zero_measure_rear = (f'[apply {proper(rear)} '
                             f'[forall-elim {length_total} {rear} [hypothesis]] {zero_rear_proper}]')
        zero_finish = (f'[exists-elim {length_result(rear)} "nr" {zero_measure_rear} '
                       f'[with-length-result {rear} "nr" [hypothesis] {zero_finish}]]')
        zero = '[ev-int "0"]'
        zero_method = (f'[intro [intro [rewrite-integer "boundary_index" {zero} '
                       f'[length-results-equal {nil} [hypothesis] [evaluate-known]] {zero_finish}]]]')
        boundary_tree = list_shapes("front", rear, lambda nf: (
            list_shapes("rear", long_front if nf == 3 else cells("front", nf),
                        lambda nr: boundary_cases[nf, nr]) if nf else zero_method))
        boundary_tree = boundary_aux(f'[with-aux {length_total} {length_proof} {boundary_tree}]')
        boundary_refs = '[["front" bound] ["rear" bound] ["boundary_index" integer]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {boundary_refs} [] '
                   f'{composed_boundary} {boundary_tree})', 'true')
        self.check(f'(sj.check-context {mutated} [validated-calls] {boundary_refs} [] '
                   f'{composed_boundary} {boundary_tree})', 'false')

        # Quantify the boundary's index so the positive-index proof can
        # specialize it at n + 1 without changing the translated guard.
        args = (v("rear"), v("front"), index)
        boundary_theorem = composed_boundary
        boundary_intro = boundary_tree
        for name, quantifier in (("boundary_index", "forall-integer"), ("front", "forall"), ("rear", "forall")):
            binder = name + "_arg"
            boundary_theorem = f'[{quantifier} "{binder}" {boundary_theorem.replace(v(name), v(binder))}]'
            boundary_intro = f'[{quantifier}-intro "{name}" {boundary_intro}]'
        positive_req = boundary_req.replace(boundary_index, index)
        positive_ensure = boundary_ensure.replace(boundary_index, index)
        measure_front = length(v("front"), v("front_count"))
        at_boundary = (f'[apply {length(v("front"), index)} '
                       f'[apply {positive_req} [forall-elim-many {boundary_theorem} '
                       f'[{" ".join(args)}] [hypothesis]] [hypothesis]] '
                       f'[length-at-equal-index {v("front_count")} [hypothesis] [evaluate-known]]]')

        front_lt = f'[returns "Erlang.erlang" "<" [{index} {v("front_count")}] [ev-atom "true"]]'
        below = (f'[apply {front_lt} [apply {length(cons(head, source), v("front_count"))} '
                 f'[apply {requirement} {measured_proof_at_front} [hypothesis]] [hypothesis]] [evaluate-known]]')
        below = (f'[cases-list "front" "first" "source" '
                 f'[contradict-boolean "Erlang.erlang" "<" [{index} {v("front_count")}] '
                 f'[evaluate-known] [rewrite-integer "front_count" {zero} '
                 f'[length-results-equal {nil} [hypothesis] [evaluate-known]] [evaluate-known]]] '
                 f'{below} [length-nonlist-contradiction "front" {v("front_count")} [hypothesis]]]')

        # Above the front, an empty rear is impossible by the original
        # upper guard. A cons rear uses the checked combined right path.
        empty_queue = queue(nil, v("front"))
        empty_req = positive_req.replace(boundary_queue, empty_queue)
        empty_upper = f'[returns "Erlang.erlang" "=<" [{index} {v("front_count")}] [ev-atom "true"]]'
        empty_length = f'[returns "Erlang.queue" "len" [{empty_queue}] {v("front_count")}]'
        empty_rear = (f'[apply {empty_upper} [vacuous] [andalso-right-bind {empty_req} [hypothesis] '
                      f'{empty_length} [with-list-length "front" {v("front_count")} [hypothesis] [evaluate-known]]]]')
        above_body = (above_front_proof.replace(v("index_before"), n)
                      .replace('[rewrite-integer "index_before"', '[rewrite-integer "n"')
                      .replace(v("measured_front"), v("front_count")))
        above_req = public_requirement.replace(v("index_before"), n)
        above_compare = after_front.replace(v("index_before"), n).replace(v("measured_front"), v("front_count"))
        above_rear_measure = length(full_rear, v("measured_rear"))
        above = (f'[apply {above_compare} [apply {measure_front} [apply {above_rear_measure} '
                 f'[apply {above_req} {above_body} [hypothesis]] [hypothesis]] [hypothesis]] [evaluate-known]]')
        above_valid = valid.replace(original, rear_queue)
        above_proper = (f'[andalso-part "left" {above_valid} '
                        f'[andalso-path ["left" "right"] {above_req} [hypothesis]]]')
        above_measure = (f'[apply {proper(full_rear)} [forall-elim {length_total} {full_rear} [hypothesis]] '
                         f'{above_proper}]')
        above = (f'[exists-elim {length_result(full_rear)} "measured_rear" {above_measure} '
                 f'[with-length-result {full_rear} "measured_rear" [hypothesis] {above}]]')
        invalid_rear = (f'[apply {proper(rear)} [vacuous] '
                        f'[andalso-part "left" {valid.replace(original, boundary_queue)} '
                        f'[andalso-path ["left" "right"] {positive_req} [hypothesis]]]]')
        above = f'[cases-list "rear" "first" "source" {empty_rear} {above} {invalid_rear}]'
        positive_body = (f'[cases-integer-expression-relation {index} {v("front_count")} {below} '
                         f'[cases-integer-expression-relation {v("front_count")} {index} {above} {at_boundary}]]')
        positive_measure = (f'[apply {proper(v("front"))} [forall-elim {length_total} {v("front")} [hypothesis]] '
                            f'[andalso-part "right" {valid.replace(original, boundary_queue)} '
                            f'[andalso-path ["left" "right"] {positive_req} [hypothesis]]]]')
        positive = (f'[with-aux {length_total} {length_proof} '
                    f'[with-aux {boundary_theorem} {boundary_intro} [intro '
                    f'[exists-elim {length_result(v("front"))} "front_count" {positive_measure} '
                    f'[with-length-result {v("front")} "front_count" [hypothesis] {positive_body}]]]]]')
        zero_req = positive_req.replace(index, zero)
        zero_claim = positive_ensure.replace(index, zero)
        zero_items = v("zero_items")
        zero_append = append(v("front"), back, zero_items)
        zero_finish = (f'[with-fact {rev_back} [hypothesis] '
                       f'[with-fact {zero_append} [hypothesis] '
                       f'[with-fact {to_list(boundary_queue, zero_items)} [evaluate-known] [evaluate-known]]]]')
        zero_finish = (f'[exists-elim {ex("out", append(v("front"), back, v("out")))} "zero_items" '
                       f'[apply {length(v("front"), v("nf"))} '
                       f'[forall-elim-many {app_total} [{v("front")} {back} {v("nf")}] [hypothesis]] [hypothesis]] '
                       f'{zero_finish}]')
        zero_finish = (f'[exists-elim {zero_reverse} "back" '
                       f'[apply {len_rear} {rear_specialize} [hypothesis]] {zero_finish}]')
        for items, size_name, side in ((v("front"), "nf", "right"), (rear, "nr", "left")):
            proper_items = (f'[andalso-part "{side}" {valid.replace(original, boundary_queue)} '
                            f'[andalso-path ["left" "right"] {zero_req} [hypothesis]]]')
            obtain = (f'[apply {proper(items)} [forall-elim {length_total} {items} [hypothesis]] '
                      f'{proper_items}]')
            list_name = "front" if side == "right" else "rear"
            zero_finish = (f'[exists-elim {length_result(items)} "{size_name}" {obtain} '
                           f'[with-length-result {items} "{size_name}" [hypothesis] '
                           f'[with-list-length "{list_name}" {v(size_name)} [hypothesis] {zero_finish}]]]')
        zero_proof = (f'[with-aux {length_total} {length_proof} [with-aux {rev_total} {rev_proof} '
                      f'[with-aux {app_total} {app_proof} [intro {zero_finish}]]]]')

        actual_index = v("index")
        actual_req = positive_req.replace(index, actual_index)
        actual_claim = positive_ensure.replace(index, actual_index)
        predecessor = f'[ev-add {actual_index} [ev-int "-1"]]'
        successor = (f'[exists-nonnegative-integer "pred" '
                     f'[returns "Erlang.erlang" "=:=" [{actual_index} [ev-add {v("pred")} {one}]] '
                     '[ev-atom "true"]]]')
        all_indices = (f'[cases-integer-bound "index" "0" [vacuous] '
                       f'[cases-integer-bound "index" "1" '
                       f'[rewrite-integer "index" {zero} [evaluate-known] {zero_proof}] '
                       f'[exists-nonnegative-integer-elim {successor} "n" '
                       f'[exists-nonnegative-integer-intro {predecessor} [evaluate-known]] '
                       f'[rewrite-integer "index" {index} [hypothesis] positive-proof]]]]')
        tuple_theorem = impl(actual_req, actual_claim)
        tuple_proof = 'indices-proof'
        for name, quantifier in (("index", "forall-integer"), ("front", "forall"), ("rear", "forall")):
            binder = name + "_arg"
            tuple_theorem = f'[{quantifier} "{binder}" {tuple_theorem.replace(v(name), v(binder))}]'
            tuple_proof = f'[{quantifier}-intro "{name}" {tuple_proof}]'
        certificate = (
            '[cases-integer "index" [cases-tuple "queue" ["input_rear" "input_front"] '
            f'[returns [with-aux {tuple_theorem} {tuple_proof} '
            f'[forall-elim-many {tuple_theorem} [{v("input_rear")} {v("input_front")} {actual_index}] '
            '[hypothesis]]]] '
            f'[returns [intro [apply {valid.replace(original, v("queue"))} '
            '[intro [contradict-boolean "Elixir.QueueProofsTest" "valid_queue" [[ev-var "queue"]] '
            '[hypothesis] [evaluate-known]]] '
            f'[andalso-path ["left" "right"] {actual_req.replace(boundary_queue, v("queue"))} '
            '[hypothesis]]]]]] '
            f'[returns [intro [apply [returns "Erlang.erlang" "is_integer" [{actual_index}] [ev-atom "true"]] '
            f'[intro [contradict-boolean "Erlang.erlang" "is_integer" [{actual_index}] [hypothesis] [evaluate-known]]] '
            f'[andalso-path ["left" "left" "left"] {actual_req.replace(boundary_queue, v("queue"))} '
            '[hypothesis]]]]]]')
        with tempfile.TemporaryDirectory() as directory:
            parts = [boundary_intro, positive.replace(boundary_intro, 'boundary-proof'), all_indices, certificate]
            paths = [Path(directory) / f"positive-{i}.shen" for i in range(len(parts))]
            for path, part in zip(paths, parts):
                path.write_text(part.replace("[", "(").replace("]", ")"))
            boundary_data, main_data, indices_data, certificate_data = (
                f'(sd.read {json.dumps(str(path))})' for path in paths)
            positive_data = f'(subst {boundary_data} boundary-proof {main_data})'
            proof_data = f'(subst {positive_data} positive-proof {indices_data})'
            refs = '[["rear" bound] ["front" bound] ["index" integer]]'
            self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] '
                       f'{impl(actual_req, actual_claim)} {proof_data})', 'true')
            full_certificate = f'(subst {proof_data} indices-proof {certificate_data})'
            source = (certificate.replace('indices-proof', all_indices).replace('positive-proof', positive)
                      .replace("[", "(").replace("]", ")"))
            if export := os.environ.get("LYNX_QUEUE_CERTIFICATE_PATH"):
                Path(export).write_text(json.dumps({
                    "Elixir.QueueProofsTest.laws.split_preserves_ordered_partition/2": source,
                }) + "\n")
            files_path = Path(directory) / "files.sexp"
            for translated, expected in ((fs, 'true'), (mutated, 'false')):
                files_path.write_text(translated.replace("[", "(").replace("]", ")"))
                harness = (f'(let Files (sd.read {json.dumps(str(files_path))}) '
                           f'(sk.rule Files (hd (sk.laws Files Files)) [] [] [] {full_certificate}))')
                self.check(harness, expected)
