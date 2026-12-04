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
            for name in reversed(["r1", "acc", "f2"]):
                out = f'[forall "{name}" {out}]'
            return out

        def body(xs):
            return (f'[forall-nonnegative-integer "n" [forall-nonnegative-integer "spare" '
                    f'{params(xs, var("n"), var("spare"))}]]')

        theorem = f'[forall "front" {body(var("front"))}]'
        intros = lambda p: ('[forall-nonnegative-integer-intro "index" '
                            '[forall-nonnegative-integer-intro "restcount" '
                            '[forall-intro "rear" [forall-intro "acc0" '
                            f'[forall-intro "fend" [intro {p}]]]]]]')
        n, spare = var("index"), var("restcount")
        rear, acc, fend = var("rear"), var("acc0"), var("fend")
        nil = '[ev-nil]'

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
        ih = (f'[forall-elim-many {params(t, count, spare)} [{rear} {cons(h, acc)} {fend}] '
              f'[forall-nonnegative-integer-elim {after_n} {spare} '
              f'[forall-nonnegative-integer-elim {ih_body} {count} [hypothesis]]]]')
        ih_result = proposition(t, count, spare, rear, cons(h, acc), fend)
        obtain = f'[apply {tail_length} {ih} {tail_proof}]'
        p, s, r = var("part"), var("remain"), var("reversed")
        facts = terms(t, count, spare, rear, cons(h, acc), fend, p, s, r)
        joined = conjunction(facts)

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
        inner = proofs[-1]
        for q in reversed(proofs[:-1]):
            inner = f'[and-intro {q} {inner}]'
        inner = f'[exists-intro {cons(h,p)} [exists-intro {s} [exists-intro {r} {inner}]]]'
        for i in reversed(range(len(facts))):
            inner = f'[with-fact {facts[i]} {projection(i)} {inner}]'
        # Length(cons part) needs a scoped length witness for part.
        inner = f'[with-list-length "part" {count} {projection(0)} {inner}]'
        exists_r = f'[exists "rev" {conjunction(terms(t, count, spare, rear, cons(h, acc), fend, p, s, var("rev")))}]'
        exists_s = f'[exists "suffix" [exists "rev" {conjunction(terms(t, count, spare, rear, cons(h, acc), fend, p, var("suffix"), var("rev")))}]]'
        positive = (f'[exists-elim {ih_result} "part" {obtain} '
                    f'[exists-elim {exists_s} "remain" [hypothesis] '
                    f'[exists-elim {exists_r} "reversed" [hypothesis] {inner}]]]')
        cons_proof = intros(f'[cases-integer-bound "index" "1" {zero_case(source)} {positive}]')
        proof = f'[induct-list "head" "tail" {nil_proof} {cons_proof} {other}]'
        wrong_order = theorem.replace(
            append(var("prefix"), var("suffix"), var("front")),
            append(var("suffix"), var("prefix"), var("front")))
        return theorem, proof, wrong_order, proposition
