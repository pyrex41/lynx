"""Ordered existential decomposition of the translated queue front worker."""
import copy
import json
from pathlib import Path
import unittest

import test_otp_unzip_worker as fixture
import test_return_judgment as judgment

ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(judgment.HOST.is_file(), "set LYNX_SHEN_HOST to Shen/JIT")
class QueueSplitDecomposition(unittest.TestCase):
    check = judgment.ReturnJudgmentTests.check

    def test_decomposition(self):
        for side in ("front", "rear"):
            with self.subTest(side=side):
                self.prove_decomposition(side)

    def test_unbounded_lists_split_partition(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_original_law.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        theorem, proof, wrong_order, partition = self.decomposition("lists")
        self.check(f'(sj.check {fs} [validated-calls] {theorem} {proof})', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {wrong_order} {proof})', 'false')
        mutated = copy.deepcopy(files)
        worker = next(d for d in mutated[0]["contents"] if d["name"] == "split" and len(d["params"]) == 3)
        recursive_args = worker["body"]["cases"][1]["body"]["body"]["args"]
        recursive_args[2] = recursive_args[2]["tail"]
        bad = '[' + ' '.join(map(fixture.data, mutated)) + ']'
        self.check(f'(sj.check {bad} [validated-calls] {theorem} {proof})', 'false')

        proposition, public_proof, _ = self.public_lists_partition(theorem, proof, partition)
        self.check(f'(sj.check {fs} [validated-calls] {proposition} {public_proof})', 'true')
        self.check(f'(sj.check {bad} [validated-calls] {proposition} {public_proof})', 'false')

    @staticmethod
    def public_lists_partition(theorem, proof, partition):
        xs, n, spare = ('[ev-var "xs"]', '[ev-var "n"]', '[ev-var "spare_count"]')
        nil, zero = '[ev-nil]', '[ev-int "0"]'
        size = f'[ev-add {n} {spare}]'
        measure = f'[returns "Erlang.erlang" "length" [{xs}] {size}]'
        empty_length = f'[returns "Erlang.erlang" "length" [{nil}] {zero}]'
        result = partition(xs, n, spare, zero, nil, nil)
        suffix_body = result.removeprefix('[exists "prefix" ')[:-1].replace('"prefix"', '"left"')
        rev_body = suffix_body.removeprefix('[exists "suffix" ')[:-1].replace('"suffix"', '"right"')
        left, right, rev = ('[ev-var "left"]', '[ev-var "right"]', '[ev-var "rev_witness"]')
        left_len = f'[returns "Erlang.erlang" "length" [{left}] {n}]'
        right_len = f'[returns "Erlang.erlang" "length" [{right}] {spare}]'
        joined = f'[returns "Erlang.erlang" "++" [{left} {right}] {xs}]'
        reversed_left = f'[returns "Erlang.lists" "reverse" [{left} {nil}] {rev}]'
        ordered = f'[returns "Erlang.lists" "reverse" [{rev} {nil}] [ev-var "ordered"]]'
        worker = (f'[returns "Erlang.lists" "split" [{n} {xs} {nil}] '
                  f'[ev-tuple [[ev-var "ordered"] {right}]]]')
        ordered_worker = f'[exists "ordered" [and {ordered} {worker}]]'
        public = (f'[returns "Erlang.lists" "split" [{n} {xs}] [ev-tuple [{left} {right}]]]')
        worker_at_left = worker.replace('[ev-var "ordered"]', left)
        fresh_order = '[ev-var "ordered_result"]'
        fresh_worker = worker.replace('[ev-var "ordered"]', fresh_order)
        fresh_reverse = ordered.replace('[ev-var "ordered"]', fresh_order)
        inner = (f'[with-fact {worker_at_left} '
                 f'[exists-reverse-equal {ordered_worker} "ordered_result" {left} [{rev} {nil}] '
                 f'{fresh_worker} '
                 f'[and-right {reversed_left} [and-right {joined} [and-right {right_len} [and-right {left_len} [hypothesis]]]]] '
                 f'[reverse-empty-involution [and-left {ordered_worker} [and-right {joined} [and-right {right_len} [and-right {left_len} [hypothesis]]]]]] '
                 f'[and-left {fresh_worker} [hypothesis]] '
                 f'[and-right {fresh_reverse} [hypothesis]]] '
                 '[evaluate-known]]')
        # The public wrapper must return these same ordered witnesses.
        final = (f'[exists-intro {left} [exists-intro {right} [and-intro '
                 f'[and-left [and {right_len} [and {joined} [and {reversed_left} {ordered_worker}]]] [hypothesis]] '
                 f'[and-intro [and-left [and {joined} [and {reversed_left} {ordered_worker}]] '
                 f'[and-right {left_len} [hypothesis]]] '
                 f'[and-intro [and-left [and {reversed_left} {ordered_worker}] '
                 f'[and-right {right_len} [and-right {left_len} [hypothesis]]]] {inner}]]]]]')
        obtain = (f'[apply {measure} [apply {empty_length} '
                  f'[forall-elim-many {theorem} [{xs} {n} {spare} {zero} {nil} {nil}] [hypothesis]] '
                  '[evaluate-known]] [hypothesis]]')
        public_proof = (f'[with-aux {theorem} {proof} [intro '
                        f'[with-list-length "xs" {size} [hypothesis] '
                        f'[exists-elim {result} "left" {obtain} '
                        f'[exists-elim {suffix_body} "right" [hypothesis] '
                        f'[exists-elim {rev_body} "rev_witness" [hypothesis] {final}]]]]]]')
        conclusion = (f'[exists "prefix_result" [exists "suffix_result" '
                      f'[and {left_len} [and {right_len} [and {joined} {public}]]]]]')
        conclusion = conclusion.replace(left, '[ev-var "prefix_result"]').replace(
            right, '[ev-var "suffix_result"]')
        def specialize(items, index, remaining):
            body = f'[implies {measure} {conclusion}]'
            return body.replace(xs, items).replace(n, index).replace(spare, remaining)

        public_theorem = specialize('[ev-var "items_arg"]', '[ev-var "index_arg"]', '[ev-var "remaining_arg"]')
        for kind, name in reversed((
            ("forall", "items_arg"),
            ("forall-nonnegative-integer", "index_arg"),
            ("forall-nonnegative-integer", "remaining_arg"),
        )):
            public_theorem = f'[{kind} "{name}" {public_theorem}]'
        public_proof = (f'[forall-intro "xs" [forall-nonnegative-integer-intro "n" '
                        f'[forall-nonnegative-integer-intro "spare_count" {public_proof}]]]')
        return public_theorem, public_proof, specialize

    def prove_decomposition(self, side):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp_queue_split_workers.json").read_text())
        fs = '[' + ' '.join(map(fixture.data, files)) + ']'
        theorem, proof, wrong_order, _ = self.decomposition(side)
        self.check(f'(sj.check {fs} [validated-calls] {theorem} {proof})', 'true')
        self.assertNotEqual(wrong_order, theorem)
        self.check(f'(sj.check {fs} [validated-calls] {wrong_order} {proof})', 'false')
        for swap in (False, True):
            mutated = copy.deepcopy(files)
            worker_index, acc_index = (2, 3) if side == "front" else (3, 4)
            args = mutated[1]["contents"][worker_index]["body"]["cases"][1]["body"]["body"]["args"]
            cell = args[acc_index]
            if swap:
                cell["head"], cell["tail"] = cell["tail"], cell["head"]
            else:
                args[acc_index] = cell["tail"]
            bad = '[' + ' '.join(map(fixture.data, mutated)) + ']'
            self.check(f'(sj.check {bad} [validated-calls] {theorem} {proof})', 'false')

    @staticmethod
    def decomposition(side):
        var = lambda s: f'[ev-var "{s}"]'
        integer = lambda s: f'[ev-int "{s}"]'
        add = lambda x, y: f'[ev-add {x} {y}]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        length = lambda xs, n: f'[returns "Erlang.erlang" "length" [{xs}] {n}]'
        append = lambda xs, tail, out: f'[returns "Erlang.erlang" "++" [{xs} {tail}] {out}]'
        reverse = lambda xs, acc, out: f'[returns "Erlang.lists" "reverse" [{xs} {acc}] {out}]'
        tuple_ = lambda r, f, r1, rest: (
            f'[ev-tuple [[ev-tuple [{r} {f}]] [ev-tuple [{r1} {rest}]]]]'
            if side == "front" else
            f'[ev-tuple [[ev-tuple [{rest} {r1}]] [ev-tuple [{f} {r}]]]]')
        worker = lambda n, xs, r1, acc, f2, out: (
            f'[returns "Erlang.queue" "split_f1_to_r2" [{n} {r1} {xs} {acc} {f2}] {out}]'
            if side == "front" else
            f'[returns "Erlang.queue" "split_r1_to_f2" [{n} {xs} {r1} {f2} {acc}] {out}]')

        def terms(xs, n, spare, r1, acc, f2, prefix, suffix, rev):
            if side == "lists":
                return [
                    length(prefix, n), length(suffix, spare), append(prefix, suffix, xs),
                    reverse(prefix, acc, rev),
                    f'[exists "ordered" [and {reverse(rev, "[ev-nil]", var("ordered"))} '
                    f'[returns "Erlang.lists" "split" [{n} {xs} {acc}] '
                    f'[ev-tuple [{var("ordered")} {suffix}]]]]]',
                ]
            return [
                length(prefix, n),
                length(suffix, spare),
                append(prefix, suffix, xs),
                reverse(prefix, acc, rev),
                worker(n, xs, r1, acc, f2, tuple_(rev, f2, r1, suffix)),
            ]

        def conjunction(items):
            out = items[-1]
            for item in reversed(items[:-1]):
                out = f'[and {item} {out}]'
            return out

        def proposition(xs, n, spare, r1, acc, f2):
            out = conjunction(terms(xs, n, spare, r1, acc, f2,
                                    var("prefix"), var("suffix"), var("rev")))
            for name in reversed(["prefix", "suffix", "rev"]):
                out = f'[exists "{name}" {out}]'
            return out

        def params(xs, n, spare):
            out = f'[implies {length(xs, add(n, spare))} {proposition(xs, n, spare, var("r1"), var("acc"), var("f2"))}]'
            if side == "lists":
                out = f'[implies {length(var("acc"), var("r1"))} {out}]'
            for name in reversed(["r1", "acc", "f2"]):
                quantifier = "forall-integer" if side == "lists" and name == "r1" else "forall"
                out = f'[{quantifier} "{name}" {out}]'
            return out

        def body(xs):
            return (f'[forall-nonnegative-integer "n" [forall-nonnegative-integer "spare" '
                    f'{params(xs, var("n"), var("spare"))}]]')

        theorem = f'[forall "front" {body(var("front"))}]'
        intros = lambda p: ('[forall-nonnegative-integer-intro "index" '
                            '[forall-nonnegative-integer-intro "restcount" '
                            + ('[forall-integer-intro "rear" ' if side == "lists" else '[forall-intro "rear" ')
                            + '[forall-intro "acc0" [forall-intro "fend" '
                            + (f'[intro [intro {p}]]' if side == "lists" else f'[intro {p}]')
                            + ']]]]]')
        n, spare = var("index"), var("restcount")
        rear, acc, fend = var("rear"), var("acc0"), var("fend")
        nil = '[ev-nil]'
        def rev_exists(xs, tail):
            return f'[exists "out" {reverse(xs, tail, var("out"))}]'

        def rev_params(xs):
            return (f'[forall "base_tail" [forall-integer "base_size" '
                    f'[implies {length(xs, var("base_size"))} {rev_exists(xs, var("base_tail"))}]]]')

        rev_total = f'[forall "base_list" {rev_params(var("base_list"))}]'
        rh, rt, ra, rn = map(var, ("rh", "rt", "ra", "rn"))
        shorter = add(rn, integer("-1"))
        moved = cons(rh, ra)
        step = (f'[exists-elim {rev_exists(rt, moved)} "recursive_rev" '
                f'[apply {length(rt, shorter)} '
                f'[forall-elim-many {rev_params(rt)} [{moved} {shorter}] [hypothesis]] '
                f'[length-cons-tail {rh} [normalize-return [hypothesis]]]] '
                f'[exists-intro {var("recursive_rev")} '
                f'[with-fact {reverse(rt, moved, var("recursive_rev"))} [hypothesis] [evaluate-known]]]]')

        def rev_intro(inner):
            return f'[forall-intro "ra" [forall-integer-intro "rn" [intro {inner}]]]'

        rev_proof = (f'[induct-list "rh" "rt" {rev_intro(f"[exists-intro {ra} [evaluate-known]]")} '
                     f'{rev_intro(step)} '
                     f'{rev_intro(f"[length-nonlist-contradiction \"base_list\" {rn} [hypothesis]]")}]')

        # For index zero, the empty moved piece and the entire input are the
        # witnesses; the size premise supplies the suffix length.
        def zero_case(xs):
            facts = terms(xs, n, spare, rear, acc, fend, nil, xs, acc)
            proofs = [
                '[normalize-return [evaluate-known]]',
                '[normalize-return [hypothesis]]',
                '[evaluate-known]', '[evaluate-known]', '[evaluate-known]',
            ]
            out = proofs[-1]
            for p in reversed(proofs[:-1]):
                out = f'[and-intro {p} {out}]'
            if side == "lists":
                rev = var("base_reverse")
                empty_reverse = reverse(acc, nil, rev)
                final = f'[exists-intro {rev} [and-intro [hypothesis] [evaluate-known]]]'
                proof = final
                for item in reversed(proofs[:-1]):
                    proof = f'[and-intro {item} {proof}]'
                return (f'[exists-elim [exists "out" {reverse(acc, nil, var("out"))}] "base_reverse" '
                        f'[apply {length(acc, rear)} [forall-elim-many {rev_total} [{acc} {nil} {rear}] [hypothesis]] [hypothesis]] '
                        f'[exists-intro {nil} [exists-intro {xs} [exists-intro {acc} '
                        f'[with-fact {empty_reverse} [hypothesis] {proof}]]]]]')
            return f'[exists-intro {nil} [exists-intro {xs} [exists-intro {acc} {out}]]]'

        # [induct-list] also covers non-lists. A successful length excludes
        # those; empty input excludes positive index.
        nil_positive = f'[length-empty-contradiction {add(n, spare)} [hypothesis]]'
        nil_proof = intros(f'[cases-integer-bound "index" "1" {zero_case(nil)} {nil_positive}]')
        other = intros(f'[length-nonlist-contradiction "front" {add(n, spare)} [hypothesis]]')

        h, t = var("head"), var("tail")
        source = cons(h, t)
        count = add(n, integer("-1"))
        tail_length = length(t, add(count, spare))
        derived = length(t, add(add(n, spare), integer("-1")))
        tail_proof = (f'[apply {derived} [intro [normalize-return [hypothesis]]] '
                      f'[length-cons-tail {h} [hypothesis]]]')
        ih_body = body(t)
        after_n = f'[forall-nonnegative-integer "spare" {params(t, count, var("spare"))}]'
        acc_size = add(rear, integer("1")) if side == "lists" else rear
        ih = (f'[forall-elim-many {params(t, count, spare)} [{acc_size} {cons(h, acc)} {fend}] '
              f'[forall-nonnegative-integer-elim {after_n} {spare} '
              f'[forall-nonnegative-integer-elim {ih_body} {count} [hypothesis]]]]')
        if side == "lists":
            acc_length = length(cons(h, acc), acc_size)
            ih = (f'[apply {acc_length} {ih} [with-list-length "acc0" {rear} [hypothesis] '
                  '[normalize-return [evaluate-known]]]]')
        ih_result = proposition(t, count, spare, acc_size, cons(h, acc), fend)
        obtain = f'[apply {tail_length} {ih} {tail_proof}]'
        p, s, r = var("part"), var("remain"), var("reversed")
        facts = terms(t, count, spare, acc_size, cons(h, acc), fend, p, s, r)
        def projection(i):
            proof = '[hypothesis]'
            for item in facts[:i]:
                proof = f'[and-right {item} {proof}]'
            if i < len(facts) - 1:
                proof = f'[and-left {conjunction(facts[i + 1:])} {proof}]'
            return proof

        # Use the checked recursive facts as evaluator facts. Each conjunct is
        # still extracted from the single checked existential hypothesis.
        proofs = ['[normalize-return [evaluate-known]]', projection(1),
                  '[evaluate-known]', '[evaluate-known]', '[evaluate-known]']
        fact_count = len(facts)
        if side == "lists":
            ordered = var("ordered_part")
            ordering = reverse(r, nil, ordered)
            recursive = (f'[returns "Erlang.lists" "split" [{count} {t} {cons(h, acc)}] '
                         f'[ev-tuple [{ordered} {s}]]]')
            proofs[-1] = (f'[exists-intro {ordered} [and-intro [and-left {recursive} [hypothesis]] '
                          f'[with-fact {recursive} [and-right {ordering} [hypothesis]] [evaluate-known]]]]')
            fact_count -= 1
        inner = proofs[-1]
        for q in reversed(proofs[:-1]):
            inner = f'[and-intro {q} {inner}]'
        inner = f'[exists-intro {cons(h,p)} [exists-intro {s} [exists-intro {r} {inner}]]]'
        for i in reversed(range(fact_count)):
            inner = f'[with-fact {facts[i]} {projection(i)} {inner}]'
        if side == "lists":
            inner = f'[exists-elim {facts[-1]} "ordered_part" {projection(4)} {inner}]'
        # Length(cons part) needs a scoped length witness for part.
        inner = f'[with-list-length "part" {count} {projection(0)} {inner}]'
        exists_r = f'[exists "rev" {conjunction(terms(t, count, spare, acc_size, cons(h, acc), fend, p, s, var("rev")))}]'
        exists_s = f'[exists "suffix" [exists "rev" {conjunction(terms(t, count, spare, acc_size, cons(h, acc), fend, p, var("suffix"), var("rev")))}]]'
        positive = (f'[exists-elim {ih_result} "part" {obtain} '
                    f'[exists-elim {exists_s} "remain" [hypothesis] '
                    f'[exists-elim {exists_r} "reversed" [hypothesis] {inner}]]]')
        cons_proof = intros(f'[cases-integer-bound "index" "1" {zero_case(source)} {positive}]')
        proof = f'[induct-list "head" "tail" {nil_proof} {cons_proof} {other}]'
        if side == "lists":
            proof = f'[with-aux {rev_total} {rev_proof} {proof}]'
        wrong_order = theorem.replace(
            append(var("prefix"), var("suffix"), var("front")),
            append(var("suffix"), var("prefix"), var("front")))
        return theorem, proof, wrong_order, proposition
