"""Symbolic checks against workers translated from pinned OTP 29.1.2."""
import json
import copy
import re
import os
import subprocess
import tempfile
from pathlib import Path
import unittest

import test_return_judgment as judgment
import test_kernel as tk

ROOT = Path(__file__).resolve().parents[2]
LEAD_LENGTH_RULES = '[length-cons-tail Head Proof]' in (
    ROOT / "Shen/shen/return_judgment.shen"
).read_text()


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


def certificate_data(source):
    tokens = re.findall(r'"(?:\\.|[^"\\])*"|\[|\]|[^\s\[\]]+', source)
    def parse(pos):
        token = tokens[pos]
        if token == '[':
            values = []
            pos += 1
            while tokens[pos] != ']':
                value, pos = parse(pos)
                values.append(value)
            return values, pos + 1
        if token.startswith('"'):
            return json.loads(token), pos + 1
        return (int(token) if re.fullmatch(r'-?\d+', token) else tk.Symbol(token)), pos + 1
    result, end = parse(0)
    if end != len(tokens):
        raise ValueError("trailing certificate tokens")
    return result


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

    def test_guarded_worker_totality_by_list_induction(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        shen_files = '[' + ' '.join(map(data, files)) + ']'
        v = lambda name: f'[ev-var "{name}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        rev = lambda x, y: call("Erlang.lists", "reverse", [x], y)
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        exists = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        impl = lambda p, q: f'[implies {p} {q}]'
        total_reverse = all_("z", impl(proper(v("z")), exists("r", rev(v("z"), v("r")))))
        result = lambda xs, a, b: exists("l", exists("r",
            unzip(xs, a, b, f'[ev-tuple [{v("l")} {v("r")}]]')))
        accs = lambda xs: all_("a", all_("b",
            impl(proper(v("a")), impl(proper(v("b")), result(xs, v("a"), v("b"))))))
        motive = lambda xs: impl(pairs(xs), accs(xs))
        goal = impl(total_reverse, all_("xs", motive(v("xs"))))

        def reverse_witness(arg):
            premise = exists("r", rev(arg, v("r")))
            specialized = f'[forall-elim {total_reverse} {arg} [hypothesis]]'
            return f'[apply {proper(arg)} {specialized} [hypothesis]]', premise

        left_proof, left_exists = reverse_witness(v("aa"))
        right_proof, right_exists = reverse_witness(v("bb"))
        left_fact = rev(v("aa"), v("ra"))
        right_fact = rev(v("bb"), v("rb"))
        nil_result = (f'[exists-intro {v("ra")} [exists-intro {v("rb")} '
                      f'[with-fact {left_fact} [hypothesis] '
                      f'[with-fact {right_fact} [hypothesis] [evaluate-known]]]]]')
        nil = (f'[intro [forall-intro "aa" [forall-intro "bb" [intro [intro '
               f'[exists-elim {left_exists} "ra" {left_proof} '
               f'[exists-elim {right_exists} "rb" {right_proof} {nil_result}]]]]]]]')

        tail = v("tail")
        head = v("head")
        ca = cons(v("x"), v("aa"))
        cb = cons(v("y"), v("bb"))
        specialize_ih = (f'[forall-elim-many {accs(tail)} [{ca} {cb}] '
                         f'[apply {pairs(tail)} [hypothesis] [pair-list-predicate-tail]]]')
        prove_a = f'[with-fact {proper(v("aa"))} [hypothesis] [evaluate-known]]'
        prove_b = f'[with-fact {proper(v("bb"))} [hypothesis] [evaluate-known]]'
        tail_result = result(tail, ca, cb)
        rec_proof = f'[apply {proper(cb)} [apply {proper(ca)} {specialize_ih} {prove_a}] {prove_b}]'
        inner_tail_result = exists("r", unzip(tail, ca, cb, f'[ev-tuple [{v("left_result")} {v("r")}]]'))
        answer = f'[ev-tuple [{v("left_result")} {v("right_result")}]]'
        fact = unzip(tail, ca, cb, answer)
        pair_proof = (f'[intro [forall-intro "aa" [forall-intro "bb" [intro [intro '
                      f'[exists-elim {tail_result} "left_result" {rec_proof} '
                      f'[exists-elim {inner_tail_result} "right_result" [hypothesis] '
                      f'[exists-intro {v("left_result")} [exists-intro {v("right_result")} '
                      f'[with-fact {fact} [hypothesis] [evaluate-known]]]]]]]]]]]')
        step = f'[cases-pair "head" "x" "y" {pair_proof} [vacuous]]'
        induction = f'[induct-list "head" "tail" {nil} {step} [vacuous]]'
        proof = f'[intro {induction}]'
        self.check(f'(sj.check {shen_files} [validated-calls] {goal} {proof})', 'true')
        false_goal = goal.replace('[ev-tuple [[ev-var "l"] [ev-var "r"]]]',
                                  '[ev-tuple [[ev-var "l"]]]')
        self.assertNotEqual(false_goal, goal)
        self.check(f'(sj.check {shen_files} [validated-calls] {false_goal} {proof})', 'false')
        general = all_("xs", motive(v("xs")))
        aux = all_("unused", goal)
        empty = '[ev-nil]'
        obtain_general = (f'[apply {total_reverse} '
                          f'[forall-elim {aux} {empty} [hypothesis]] [hypothesis]]')
        specialized = (f'[forall-elim-many {accs(v("input"))} [{empty} {empty}] '
                       f'[apply {pairs(v("input"))} '
                       f'[forall-elim {general} {v("input")} {obtain_general}] [hypothesis]]]')
        apply_empty = (f'[apply {proper(empty)} [apply {proper(empty)} '
                       f'{specialized} [evaluate-known]] [evaluate-known]]')
        application_goal = impl(total_reverse, all_("input", impl(pairs(v("input")),
            result(v("input"), empty, empty))))
        application = (f'[intro [with-aux {aux} [forall-intro "unused1" {proof}] '
                       f'[forall-intro "input1" [intro '
                       f'{apply_empty.replace(chr(34) + "input" + chr(34), chr(34) + "input1" + chr(34))}]]]]')
        self.check(f'(sj.check {shen_files} [validated-calls] {application_goal} {application})', 'true')
        _, reverse_one, reverse_one_proof = self.reverse_one_certificate()
        existing_reverse = exists("out", rev(v("z1"), v("out")))
        get_existing = (f'[apply {proper(v("z1"))} '
                        f'[forall-elim {reverse_one} {v("z1")} [hypothesis]] [hypothesis]]')
        discharge = (f'[forall-intro "z1" [intro [exists-elim {existing_reverse} "r1" '
                     f'{get_existing} [exists-intro {v("r1")} [hypothesis]]]]]')
        closed_proof = f'[with-aux {reverse_one} {reverse_one_proof} [apply {total_reverse} {proof} {discharge}]]'
        self.check(f'(sj.check-context {shen_files} [validated-calls] [] [{reverse_one}] {total_reverse} {discharge})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] [] [{reverse_one}] {goal} {proof})', 'true')
        self.check(f'(sj.check {shen_files} [validated-calls] {general} {closed_proof})', 'true')

    def reverse_two_certificate(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        shen_files = '[' + ' '.join(map(data, files)) + ']'
        var = lambda name: f'[ev-var "{name}"]'
        proper = lambda x: (f'[returns "Elixir.ListsProofsTest" "proper_list" '
                            f'[{x}] [ev-atom "true"]]')
        reverse = lambda xs, acc, result: (f'[returns "Erlang.lists" "reverse" '
                                           f'[{xs} {acc}] {result}]')
        exists = lambda n, p: f'[exists "{n}" {p}]'
        quantified = lambda xs: (f'[forall "acc" [exists "out" '
                                 f'{reverse(xs, var("acc"), var("out"))}]]')
        goal = f'[forall "xs" [implies {proper(var("xs"))} {quantified(var("xs"))}]]'
        base = '[intro [forall-intro "acc0" [exists-evaluate]]]'
        new_acc = f'[ev-cons {var("head")} {var("acc0")}]'
        tail = var("tail")
        recursive = exists("out", reverse(tail, new_acc, var("out")))
        tail_hyp = f'[apply {proper(tail)} [hypothesis] [list-predicate-tail]]'
        recursive_proof = f'[forall-elim {quantified(tail)} {new_acc} {tail_hyp}]'
        fact = reverse(tail, new_acc, var("answer"))
        step = (f'[intro [forall-intro "acc0" [exists-elim {recursive} "answer" '
                f'{recursive_proof} [exists-intro {var("answer")} '
                f'[with-fact {fact} [hypothesis] [evaluate-known]]]]]]')
        proof = f'[induct-list "head" "tail" {base} {step} [vacuous]]'
        return shen_files, goal, proof

    def test_reverse_two_total_on_proper_lists_with_arbitrary_accumulator(self):
        shen_files, goal, proof = self.reverse_two_certificate()
        self.check(f'(sj.check {shen_files} [validated-calls] {goal} {proof})', 'true')
        # The result is not generally equal to the original accumulator.
        false_goal = goal.replace('[ev-var "out"]', '[ev-var "acc"]')
        self.assertNotEqual(goal, false_goal)
        self.check(f'(sj.check {shen_files} [validated-calls] {false_goal} {proof})', 'false')

    def reverse_one_certificate(self):
        shen_files, reverse_two, reverse_two_proof = self.reverse_two_certificate()
        v = lambda name: f'[ev-var "{name}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        proper = lambda x: (f'[returns "Elixir.ListsProofsTest" "proper_list" '
                            f'[{x}] [ev-atom "true"]]')
        reverse1 = lambda xs, out: f'[returns "Erlang.lists" "reverse" [{xs}] {out}]'
        reverse2 = lambda xs, acc, out: f'[returns "Erlang.lists" "reverse" [{xs} {acc}] {out}]'
        exists = lambda n, p: f'[exists "{n}" {p}]'
        goal_for = lambda xs: f'[implies {proper(xs)} {exists("out", reverse1(xs, v("out")))}]'
        goal = f'[forall "items" {goal_for(v("items"))}]'
        tail1 = cons(v("b"), cons(v("c"), v("rest")))
        tail2 = cons(v("c"), v("rest"))
        acc = cons(v("c"), cons(v("b"), cons(v("a"), '[ev-nil]')))
        rest = v("rest")
        reverse2_result = exists("out", reverse2(rest, acc, v("out")))
        reverse2_quantified = (f'[forall "acc" [exists "out" '
                               f'{reverse2(rest, v("acc"), v("out"))}]]')
        reverse2_tail = (f'[apply {proper(rest)} '
                         f'[forall-elim {reverse_two} {rest} [hypothesis]] [list-predicate-tail]]')
        obtain_reverse2 = f'[forall-elim {reverse2_quantified} {acc} {reverse2_tail}]'
        recursive_fact = reverse2(rest, acc, v("answer"))
        longer = (f'[intro [with-fact {proper(tail1)} [list-predicate-tail] '
                  f'[with-fact {proper(tail2)} [list-predicate-tail] '
                  f'[exists-elim {reverse2_result} "answer" {obtain_reverse2} '
                  f'[exists-intro {v("answer")} [with-fact {recursive_fact} '
                  f'[hypothesis] [evaluate-known]]]]]]]')
        short = '[intro [exists-evaluate]]'
        second = (f'[forall-elim [forall "tail2" {goal_for(cons(v("a"), cons(v("b"), v("tail2"))))}] '
                  f'{v("tail_b")} [induct-list "c" "rest" {short} {longer} [vacuous]]]')
        first = (f'[forall-elim [forall "tail1" {goal_for(cons(v("a"), v("tail1")))}] '
                 f'{v("tail_a")} [induct-list "b" "tail_b" {short} {second} [vacuous]]]')
        proof = f'[with-aux {reverse_two} {reverse_two_proof} [induct-list "a" "tail_a" {short} {first} [vacuous]]]'
        long_goal = goal_for(cons(v("a"), tail1))
        refs = '[["a" bound] ["b" bound] ["c" bound] ["rest" bound]]'
        whole_guard = proper(cons(v("a"), tail1))
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} '
                   f'[{whole_guard}] {proper(tail1)} [list-predicate-tail])', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} '
                   f'[{whole_guard}] {proper(cons(v("a"), tail1))} [list-predicate-tail])', 'false')
        false_guard = whole_guard.replace('"true"', '"false"')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} '
                   f'[{false_guard}] {proper(tail1)} [list-predicate-tail])', 'false')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} '
                   f'[{proper(tail2)} {proper(tail1)} {whole_guard} {reverse_two}] {reverse2_result} {obtain_reverse2})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] '
                   f'[["answer" bound] ["a" bound] ["b" bound] ["c" bound] ["rest" bound]] '
                   f'[{recursive_fact}] {reverse1(cons(v("a"), tail1), v("answer"))} '
                   f'[with-fact {recursive_fact} [hypothesis] [evaluate-known]])', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] {refs} '
                   f'[{reverse_two}] {long_goal} {longer})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] '
                   f'[["a" bound] ["b" bound]] [] '
                   f'{goal_for(cons(v("a"), cons(v("b"), "[ev-nil]")))} {short})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] '
                   f'[["a" bound] ["b" bound] ["tail_b" bound]] [{reverse_two}] '
                   f'{goal_for(cons(v("a"), cons(v("b"), v("tail_b"))))} {second})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] '
                   f'[["a" bound] ["tail_a" bound]] [{reverse_two}] '
                   f'{goal_for(cons(v("a"), v("tail_a")))} {first})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] '
                   f'[["a" bound] ["tail_a" bound]] '
                   f'[{goal_for(v("tail_a"))} {reverse_two}] '
                   f'{goal_for(cons(v("a"), v("tail_a")))} {first})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] [] [{reverse_two}] '
                   f'{goal_for("[ev-nil]")} {short})', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] [["items" nonlist]] [{reverse_two}] '
                   f'{goal_for(v("items"))} [vacuous])', 'true')
        self.check(f'(sj.check-context {shen_files} [validated-calls] [] [{reverse_two}] '
                   f'{goal} [induct-list "a" "tail_a" {short} {first} [vacuous]])', 'true')
        self.check(f'(sj.check {shen_files} [validated-calls] {goal} {proof})', 'true')
        return shen_files, goal, proof

    def test_original_reverse_one_total_on_proper_lists(self):
        self.reverse_one_certificate()

    def reverse_shared_certificate(self):
        fs, reverse_two, reverse_two_proof = self.reverse_two_certificate()
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        nil = '[ev-nil]'
        proper = lambda x: (f'[returns "Elixir.ListsProofsTest" "proper_list" '
                            f'[{x}] [ev-atom "true"]]')
        reverse1 = lambda xs, out: f'[returns "Erlang.lists" "reverse" [{xs}] {out}]'
        reverse2 = lambda xs, acc, out: f'[returns "Erlang.lists" "reverse" [{xs} {acc}] {out}]'
        ex = lambda n, p: f'[exists "{n}" {p}]'
        goal_for = lambda xs: (f'[implies {proper(xs)} [exists "out" '
                               f'[and {reverse1(xs, v("out"))} {reverse2(xs, nil, v("out"))}]]]')
        goal = f'[forall "items" {goal_for(v("items"))}]'
        short = lambda result: f'[intro [exists-intro {result} [and-intro [evaluate-known] [evaluate-known]]]]'
        tail1 = cons(v("b"), cons(v("c"), v("rest")))
        tail2 = cons(v("c"), v("rest"))
        acc = cons(v("c"), cons(v("b"), cons(v("a"), nil)))
        rest = v("rest")
        result = ex("out", reverse2(rest, acc, v("out")))
        quantified = f'[forall "acc" [exists "out" {reverse2(rest, v("acc"), v("out"))}]]'
        rest_total = (f'[apply {proper(rest)} '
                      f'[forall-elim {reverse_two} {rest} [hypothesis]] [list-predicate-tail]]')
        obtain = f'[forall-elim {quantified} {acc} {rest_total}]'
        fact = reverse2(rest, acc, v("answer"))
        longer = (f'[intro [with-fact {proper(tail1)} [list-predicate-tail] '
                  f'[with-fact {proper(tail2)} [list-predicate-tail] '
                  f'[exists-elim {result} "answer" {obtain} [exists-intro {v("answer")} '
                  f'[with-fact {fact} [hypothesis] [and-intro [evaluate-known] [evaluate-known]]]]]]]]')
        second = (f'[forall-elim [forall "tail2" {goal_for(cons(v("a"), cons(v("b"), v("tail2"))))}] '
                  f'{v("tail_b")} [induct-list "c" "rest" '
                  f'{short(cons(v("b"), cons(v("a"), nil)))} {longer} [vacuous]]]')
        first = (f'[forall-elim [forall "tail1" {goal_for(cons(v("a"), v("tail1")))}] '
                 f'{v("tail_a")} [induct-list "b" "tail_b" {short(cons(v("a"), nil))} {second} [vacuous]]]')
        proof = (f'[with-aux {reverse_two} {reverse_two_proof} '
                 f'[induct-list "a" "tail_a" {short(nil)} {first} [vacuous]]]')
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        return fs, goal, proof

    def test_reverse_one_and_two_share_a_result_on_proper_lists(self):
        self.reverse_shared_certificate()

    def exact_projection_certificate(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        fs = '[' + ' '.join(map(data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        nil = '[ev-nil]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        r1 = lambda x, out: call("Erlang.lists", "reverse", [x], out)
        r2 = lambda x, acc, out: call("Erlang.lists", "reverse", [x, acc], out)
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        implies = lambda p, q: f'[implies {p} {q}]'
        both = lambda p, q: f'[and {p} {q}]'
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        bridge = all_("z", all_("w", implies(proper(v("z")),
            implies(r2(v("z"), nil, v("w")), r1(v("z"), v("w"))))))
        contract = lambda xs, p, q: all_("a", all_("b", all_("la", all_("lb",
            implies(proper(v("a")), implies(proper(v("b")),
                implies(r2(v("a"), p, v("la")), implies(r2(v("b"), q, v("lb")),
                    unzip(xs, v("a"), v("b"), tup(v("la"), v("lb")))))))))))
        relation = lambda xs: ex("p", ex("q", both(
            unzip(xs, nil, nil, tup(v("p"), v("q"))), contract(xs, v("p"), v("q")))))
        motive = lambda xs: implies(pairs(xs), relation(xs))
        goal = implies(bridge, all_("xs", motive(v("xs"))))

        def use_bridge(arg, out):
            return (f'[apply {r2(arg, nil, out)} '
                    f'[apply {proper(arg)} [forall-elim-many {bridge} [{arg} {out}] '
                    f'[hypothesis]] [hypothesis]] [hypothesis]]')

        ba, bb, bla, blb = map(v, ("ba", "bb", "bla", "blb"))
        base_contract = (f'[forall-intro "ba" [forall-intro "bb" [forall-intro "bla" '
                         f'[forall-intro "blb" [intro [intro [intro [intro '
                         f'[with-fact {r1(ba, bla)} {use_bridge(ba, bla)} '
                         f'[with-fact {r1(bb, blb)} {use_bridge(bb, blb)} [evaluate-known]]]]]]]]]]]')
        base = (f'[intro [exists-intro {nil} [exists-intro {nil} '
                f'[and-intro [evaluate-known] {base_contract}]]]]')

        tail, x, y, p, q = map(v, ("tail", "x", "y", "p1", "q1"))
        tail_base = unzip(tail, nil, nil, tup(p, q))
        tail_contract = contract(tail, p, q)
        inner = ex("q", both(unzip(tail, nil, nil, tup(p, v("q"))), contract(tail, p, v("q"))))
        single_x, single_y = cons(x, nil), cons(y, nil)
        next_p, next_q = cons(x, p), cons(y, q)

        def apply_contract(a, b, la, lb, proper_a, proper_b, pa, pb):
            selected = f'[forall-elim-many {tail_contract} [{a} {b} {la} {lb}] [and-right {tail_base} [hypothesis]]]'
            return (f'[apply {r2(b, q, lb)} [apply {r2(a, p, la)} '
                    f'[apply {proper(b)} [apply {proper(a)} {selected} {proper_a}] {proper_b}] '
                    f'{pa}] {pb}]')

        initial_tail = unzip(tail, single_x, single_y, tup(next_p, next_q))
        initial_proof = apply_contract(single_x, single_y, next_p, next_q,
                                       '[evaluate-known]', '[evaluate-known]', '[evaluate-known]', '[evaluate-known]')
        initial = f'[with-fact {initial_tail} {initial_proof} [evaluate-known]]'
        a, b, la, lb = map(v, ("a1", "b1", "la1", "lb1"))
        ashift, bshift = cons(x, a), cons(y, b)
        fa, fb = r2(a, next_p, la), r2(b, next_q, lb)
        pa = f'[with-fact {fa} [hypothesis] [evaluate-known]]'
        pb = f'[with-fact {fb} [hypothesis] [evaluate-known]]'
        tail_return = unzip(tail, ashift, bshift, tup(la, lb))
        proper_a = f'[with-fact {proper(a)} [hypothesis] [evaluate-known]]'
        proper_b = f'[with-fact {proper(b)} [hypothesis] [evaluate-known]]'
        get_tail_return = apply_contract(ashift, bshift, la, lb, proper_a, proper_b, pa, pb)
        generalized = (f'[forall-intro "a1" [forall-intro "b1" [forall-intro "la1" '
                       f'[forall-intro "lb1" [intro [intro [intro [intro [with-fact {tail_return} '
                       f'{get_tail_return} [evaluate-known]]]]]]]]]]')
        construct = (f'[exists-intro {next_p} [exists-intro {next_q} '
                     f'[and-intro {initial} {generalized}]]]')
        ih = f'[apply {pairs(tail)} [hypothesis] [pair-list-predicate-tail]]'
        pair = (f'[intro [exists-elim {relation(tail)} "p1" {ih} '
                f'[exists-elim {inner} "q1" [hypothesis] {construct}]]]')
        step = f'[cases-pair "head" "x" "y" {pair} [vacuous]]'
        proof = f'[intro [induct-list "head" "tail" {base} {step} [vacuous]]]'
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        _, shared, shared_proof = self.reverse_shared_certificate()
        z, w, witness = v("z1"), v("w1"), v("fresh")
        shared_exists = ex("out", both(r1(z, v("out")), r2(z, nil, v("out"))))
        get_shared = (f'[apply {proper(z)} [forall-elim {shared} {z} [hypothesis]] [hypothesis]]')
        witness_first, witness_second = r1(z, witness), r2(z, nil, witness)
        equal = (f'[exists-reverse-equal {shared_exists} "fresh" {w} [{z} {nil}] '
                 f'{witness_first} {get_shared} [hypothesis] '
                 f'[and-right {witness_first} [hypothesis]] '
                 f'[and-left {witness_second} [hypothesis]]]')
        bridge_proof = (f'[with-aux {shared} {shared_proof} '
                        f'[forall-intro "z1" [forall-intro "w1" [intro [intro {equal}]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {bridge} {bridge_proof})', 'true')
        general = all_("xs", motive(v("xs")))
        unconditional = f'[with-aux {bridge} {bridge_proof} [apply {bridge} {proof} [hypothesis]]]'
        self.check(f'(sj.check {fs} [validated-calls] {general} {unconditional})', 'true')
        mutation = general.replace(tup(v("la"), v("lb")), tup(v("lb"), v("la")))
        self.assertNotEqual(general, mutation)
        self.check(f'(sj.check {fs} [validated-calls] {mutation} {unconditional})', 'false')
        return fs, general, unconditional, bridge, bridge_proof

    def test_exact_projection_given_reverse_wrapper_compatibility(self):
        self.exact_projection_certificate()

    def joint_zip_certificate(self):
        _, _, _, bridge, bridge_proof = self.exact_projection_certificate()
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_zip_unzip_workers.json").read_text())
        fs = '[' + ' '.join(map(data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        nil, fail = '[ev-nil]', '[ev-atom "fail"]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        r1 = lambda x, out: call("Erlang.lists", "reverse", [x], out)
        r2 = lambda x, acc, out: call("Erlang.lists", "reverse", [x, acc], out)
        zip3 = lambda x, y, out: call("Erlang.lists", "zip", [x, y, fail], out)
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        implies = lambda p, q: f'[implies {p} {q}]'
        both = lambda p, q: f'[and {p} {q}]'
        contract = lambda xs, p, q: all_("a", all_("b", all_("la", all_("lb",
            implies(proper(v("a")), implies(proper(v("b")),
                implies(r2(v("a"), p, v("la")), implies(r2(v("b"), q, v("lb")),
                    unzip(xs, v("a"), v("b"), tup(v("la"), v("lb")))))))))))
        relation = lambda xs: ex("p", ex("q", both(zip3(v("p"), v("q"), xs),
            both(unzip(xs, nil, nil, tup(v("p"), v("q"))), contract(xs, v("p"), v("q"))))))
        motive = lambda xs: implies(pairs(xs), relation(xs))
        goal = all_("xs", motive(v("xs")))

        def use_bridge(arg, out):
            return (f'[apply {r2(arg, nil, out)} [apply {proper(arg)} '
                    f'[forall-elim-many {bridge} [{arg} {out}] [hypothesis]] [hypothesis]] [hypothesis]]')
        ba, bb, bla, blb = map(v, ("ba", "bb", "bla", "blb"))
        base_contract = (f'[forall-intro "ba" [forall-intro "bb" [forall-intro "bla" [forall-intro "blb" '
                         f'[intro [intro [intro [intro [with-fact {r1(ba, bla)} {use_bridge(ba, bla)} '
                         f'[with-fact {r1(bb, blb)} {use_bridge(bb, blb)} [evaluate-known]]]]]]]]]]]')
        base = (f'[intro [exists-intro {nil} [exists-intro {nil} '
                f'[and-intro [evaluate-known] [and-intro [evaluate-known] {base_contract}]]]]]')
        tail, x, y, p, q = map(v, ("tail", "x", "y", "p1", "q1"))
        tail_zip = zip3(p, q, tail)
        tail_base = unzip(tail, nil, nil, tup(p, q))
        tail_contract = contract(tail, p, q)
        inner = ex("q", both(zip3(p, v("q"), tail),
            both(unzip(tail, nil, nil, tup(p, v("q"))), contract(tail, p, v("q")))))
        get_zip = f'[and-left {both(tail_base, tail_contract)} [hypothesis]]'
        get_contract = f'[and-right {tail_base} [and-right {tail_zip} [hypothesis]]]'
        next_p, next_q = cons(x, p), cons(y, q)
        zip_whole = f'[with-fact {tail_zip} {get_zip} [evaluate-known]]'

        def apply_contract(a, b, la, lb, proper_a, proper_b, pa, pb):
            selected = f'[forall-elim-many {tail_contract} [{a} {b} {la} {lb}] {get_contract}]'
            return (f'[apply {r2(b, q, lb)} [apply {r2(a, p, la)} '
                    f'[apply {proper(b)} [apply {proper(a)} {selected} {proper_a}] {proper_b}] {pa}] {pb}]')
        sx, sy = cons(x, nil), cons(y, nil)
        initial_tail = unzip(tail, sx, sy, tup(next_p, next_q))
        initial_proof = apply_contract(sx, sy, next_p, next_q,
                                       '[evaluate-known]', '[evaluate-known]', '[evaluate-known]', '[evaluate-known]')
        initial = f'[with-fact {initial_tail} {initial_proof} [evaluate-known]]'
        a, b, la, lb = map(v, ("a1", "b1", "la1", "lb1"))
        ashift, bshift = cons(x, a), cons(y, b)
        fa, fb = r2(a, next_p, la), r2(b, next_q, lb)
        pa = f'[with-fact {fa} [hypothesis] [evaluate-known]]'
        pb = f'[with-fact {fb} [hypothesis] [evaluate-known]]'
        proper_a = f'[with-fact {proper(a)} [hypothesis] [evaluate-known]]'
        proper_b = f'[with-fact {proper(b)} [hypothesis] [evaluate-known]]'
        tail_return = unzip(tail, ashift, bshift, tup(la, lb))
        get_tail = apply_contract(ashift, bshift, la, lb, proper_a, proper_b, pa, pb)
        extended = (f'[forall-intro "a1" [forall-intro "b1" [forall-intro "la1" [forall-intro "lb1" '
                    f'[intro [intro [intro [intro [with-fact {tail_return} {get_tail} '
                    f'[evaluate-known]]]]]]]]]]')
        construct = (f'[exists-intro {next_p} [exists-intro {next_q} '
                     f'[and-intro {zip_whole} [and-intro {initial} {extended}]]]]')
        ih = f'[apply {pairs(tail)} [hypothesis] [pair-list-predicate-tail]]'
        pair = (f'[intro [exists-elim {relation(tail)} "p1" {ih} '
                f'[exists-elim {inner} "q1" [hypothesis] {construct}]]]')
        step = f'[cases-pair "head" "x" "y" {pair} [vacuous]]'
        proof = (f'[with-aux {bridge} {bridge_proof} [induct-list "head" "tail" {base} {step} [vacuous]]]')
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        mutated = goal.replace(zip3(v("p"), v("q"), v("xs")), zip3(v("q"), v("p"), v("xs")))
        self.assertNotEqual(mutated, goal)
        self.check(f'(sj.check {fs} [validated-calls] {mutated} {proof})', 'false')
        source = v("source1")
        zip2 = lambda a, b, out: call("Erlang.lists", "zip", [a, b], out)
        applied_goal = all_("source", implies(pairs(v("source")),
            ex("p", ex("q", both(zip2(v("p"), v("q"), v("source")),
                unzip(v("source"), nil, nil, tup(v("p"), v("q"))))))))
        source_zip = zip3(p, q, source)
        source_base = unzip(source, nil, nil, tup(p, q))
        source_contract = contract(source, p, q)
        source_inner = ex("q", both(zip3(p, v("q"), source),
            both(unzip(source, nil, nil, tup(p, v("q"))), contract(source, p, v("q")))))
        obtain = (f'[apply {pairs(source)} [forall-elim {goal} {source} [hypothesis]] [hypothesis]]')
        result = (f'[exists-intro {p} [exists-intro {q} '
                  f'[and-intro [with-fact {source_zip} '
                  f'[and-left {both(source_base, source_contract)} [hypothesis]] [evaluate-known]] '
                  f'[and-left {source_contract} [and-right {source_zip} [hypothesis]]]]]]')
        application = (f'[with-aux {goal} {proof} [forall-intro "source1" [intro '
                       f'[exists-elim {relation(source)} "p1" {obtain} '
                       f'[exists-elim {source_inner} "q1" [hypothesis] {result}]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {applied_goal} {application})', 'true')
        return fs, applied_goal, application

    def test_joint_zip_worker_and_unzip_accumulator_invariant(self):
        self.joint_zip_certificate()

    def original_zip_unzip_certificate(self):
        _, joint, joint_proof = self.joint_zip_certificate()
        request = json.loads((ROOT / "Shen/tests/fixtures/otp29_original_zip_laws.json").read_text())
        fs = '[' + ' '.join(map(data, request["files"])) + ']'
        val = '[ev-var "pairs"]'
        nil, true = '[ev-nil]', '[ev-atom "true"]'
        var = lambda name: f'[ev-var "{name}"]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        requires = call("Elixir.ListsProofsTest", "zip_unzip:requires", [val], true)
        ensures = call("Elixir.ListsProofsTest", "zip_unzip:ensures", [val], true)
        pair_list = call("Elixir.ListsProofsTest", "pair_list", [val], true)
        zip2 = lambda p, q: call("Erlang.lists", "zip", [p, q], val)
        unzip3 = lambda p, q: call("Erlang.lists", "unzip", [val, nil, nil], tup(p, q))
        relation = (f'[exists "p" [exists "q" [and {zip2(var("p"), var("q"))} '
                    f'{unzip3(var("p"), var("q"))}]]]')
        inner = (f'[exists "q" [and {zip2(var("p1"), var("q"))} '
                 f'{unzip3(var("p1"), var("q"))}]]')
        z, u = zip2(var("p1"), var("q1")), unzip3(var("p1"), var("q1"))
        get = (f'[apply {pair_list} [forall-elim {joint} {val} [hypothesis]] '
               f'[local-forward-back "zip_unzip:requires" [hypothesis]]]')
        finish = (f'[with-fact {z} [and-left {u} [hypothesis]] '
                  f'[with-fact {u} [and-right {z} [hypothesis]] [evaluate-known]]]')
        body = (f'[with-aux {joint} {joint_proof} [intro '
                f'[exists-elim {relation} "p1" {get} '
                f'[exists-elim {inner} "q1" [hypothesis] {finish}]]]]')
        self.check(f'(sj.check-context {fs} [validated-calls] [["pairs" bound]] [] '
                   f'[implies {requires} {ensures}] {body})', 'true')
        forward = '[local-forward-back "zip_unzip:requires" [hypothesis]]'
        self.check(f'(sj.check-context {fs} [validated-calls] [["pairs" bound]] '
                   f'[{requires}] {pair_list} {forward})', 'true')
        for kind in ("wrong-argument", "impure-target"):
            changed = copy.deepcopy(request)
            defs = [entry for file in changed["files"] for entry in file["contents"]]
            if kind == "wrong-argument":
                req = next(entry for entry in defs if entry.get("name") == "zip_unzip:requires")
                req["body"]["args"][0]["name"] = 1
            else:
                target = next(entry for entry in defs if entry.get("name") == "pair_list")
                target["purity"] = "impure"
            changed_fs = '[' + ' '.join(map(data, changed["files"])) + ']'
            self.check(f'(sj.check-context {changed_fs} [validated-calls] [["pairs" bound]] '
                       f'[{requires}] {pair_list} {forward})', 'false')
        return request, body

    def test_original_zip_unzip_return_judgment(self):
        request, body = self.original_zip_unzip_certificate()
        source = "(returns " + body.replace("[", "(").replace("]", ")") + ")\n"
        self.assertEqual((ROOT / "Shen/proofs/otp29_zip_unzip.sexp").read_text(), source)
        request["files"][-1]["contents"] = [
            entry for entry in request["files"][-1]["contents"] if entry["name"] == "zip_unzip"
        ]
        request["files"][-1]["contents"][0]["proof"]["source"] = source
        with tempfile.TemporaryDirectory(prefix="lynx-zip-original-") as directory:
            fixture = Path(directory) / "request.json"
            fixture.write_text(json.dumps(request))
            command = [str(ROOT / "Shen/bin/lynx-shen"), "fixture", str(fixture),
                       "--out", str(Path(directory) / "evidence")]
            if os.environ.get("LYNX_SHEN_CHECKER"):
                command.extend(["--checker", os.environ["LYNX_SHEN_CHECKER"]])
            run = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        kernel = tk.KernelBoundaryTests()
        kernel.setUp()
        try:
            certificate = certificate_data(f'[returns {body}]')
            kernel.verified(request, certificate)
            mutated = copy.deepcopy(request)
            contract = next(entry for file in mutated["files"] for entry in file["contents"]
                            if entry.get("name") == "zip_unzip_contract")
            equality = contract["body"]["body"]["cases"][0]["body"]["body"]
            self.assertEqual(equality["name"], "=:=")
            equality["name"] = "=/="
            kernel.rejected(mutated, certificate)
            wrong_wrapper = copy.deepcopy(request)
            req = next(entry for file in wrong_wrapper["files"] for entry in file["contents"]
                       if entry.get("name") == "zip_unzip:requires")
            req["body"]["name"] = "proper_list"
            kernel.rejected(wrong_wrapper, certificate)
        finally:
            kernel.tearDown()
        mutated_fs = '[' + ' '.join(map(data, mutated["files"][:-1])) + ']'
        false_result = ('[returns "Elixir.ListsProofsTest" "zip_unzip:ensures" '
                        '[[ev-nil]] [ev-atom "false"]]')
        self.check(f'(sj.check {mutated_fs} [validated-calls] {false_result} [evaluate-known])', 'true')

    def test_original_unzip_zip_guard_implies_both_tail_proper(self):
        request = json.loads((ROOT / "Shen/tests/fixtures/otp29_original_zip_laws.json").read_text())
        fs = '[' + ' '.join(map(data, request["files"][:-1])) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        call = lambda name, args: (f'[returns "Elixir.ListsProofsTest" "{name}" '
                                   f'[{" ".join(args)}] [ev-atom "true"]]')
        left, right = cons(v("h1"), v("xs")), cons(v("h2"), v("ys"))
        source = call("unzip_zip:requires", [left, right])
        pleft, pright = call("proper_list", [left]), call("proper_list", [right])
        xtail, ytail = call("proper_list", [v("xs")]), call("proper_list", [v("ys")])
        proof_left = (f'[with-fact {pleft} [andalso-path ["left" "left"] {source} [hypothesis]] '
                      f'[list-predicate-tail]]')
        proof_right = (f'[with-fact {pright} [andalso-path ["left" "right"] {source} [hypothesis]] '
                       f'[list-predicate-tail]]')
        goal = f'[implies {source} [and {xtail} {ytail}]]'
        proof = f'[intro [and-intro {proof_left} {proof_right}]]'
        refs = '[["h1" bound] ["h2" bound] ["xs" bound] ["ys" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {proof})', 'true')
        wrong = proof.replace('["left" "right"]', '["right" "left"]')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {wrong})', 'false')
        wrong = proof.replace('[andalso-path ["left" "right"]', '[andalso-path ["left" "left"]')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {wrong})', 'false')
        bad_provenance = proof.replace(f'{source} [hypothesis]]', f'{source} [evaluate-known]]')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {bad_provenance})', 'false')
        changed = copy.deepcopy(request)
        req = next(entry for file in changed["files"] for entry in file["contents"]
                   if entry.get("name") == "unzip_zip:requires")
        req["body"]["left"]["right"]["name"] = "pair_list"
        changed_fs = '[' + ' '.join(map(data, changed["files"][:-1])) + ']'
        self.check(f'(sj.check-context {changed_fs} [validated-calls] {refs} [] {goal} {proof})', 'false')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] '
                   f'[implies {source} [and {xtail} {xtail}]] {proof})', 'false')
        term = lambda p, q: f'[ev-tuple [{p} {q}]]'
        zip3 = lambda a, b, out: (f'[returns "Erlang.lists" "zip" '
                                  f'[{a} {b} [ev-atom "fail"]] {out}]')
        recursive = zip3(v("xs"), v("ys"), v("pairs"))
        whole = zip3(left, right, cons(term(v("h1"), v("h2")), v("pairs")))
        paired_goal = f'[implies {source} [implies {recursive} [and {xtail} [and {ytail} {whole}]]]]'
        paired_proof = (f'[intro [intro [and-intro {proof_left} [and-intro {proof_right} '
                        f'[with-fact {recursive} [hypothesis] [evaluate-known]]]]]]')
        paired_refs = '[["h1" bound] ["h2" bound] ["xs" bound] ["ys" bound] ["pairs" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {paired_refs} [] '
                   f'{paired_goal} {paired_proof})', 'true')
        swapped = paired_goal.replace(term(v("h1"), v("h2")), term(v("h2"), v("h1")))
        self.assertNotEqual(swapped, paired_goal)
        self.check(f'(sj.check-context {fs} [validated-calls] {paired_refs} [] '
                   f'{swapped} {paired_proof})', 'false')

    @unittest.skipUnless(LEAD_LENGTH_RULES,
                         "requires lead's length-cons-tail and normalize rules")
    def test_original_guard_factors_paired_zip_cons_with_equal_tail_lengths(self):
        request = json.loads((ROOT / "Shen/tests/fixtures/otp29_original_zip_laws.json").read_text())
        fs = '[' + ' '.join(map(data, request["files"][:-1])) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda h, t: f'[ev-cons {h} {t}]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        truth = '[ev-atom "true"]'
        left, right = cons(v("h1"), v("xs")), cons(v("h2"), v("ys"))
        guard = call("Elixir.ListsProofsTest", "unzip_zip:requires", [left, right], truth)
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], truth)
        length = lambda x, n: call("Erlang.erlang", "length", [x], n)
        zip3 = lambda x, y, out: call("Erlang.lists", "zip", [x, y, '[ev-atom "fail"]'], out)
        rec = zip3(v("xs"), v("ys"), v("pairs"))
        zipped = zip3(left, right, cons(f'[ev-tuple [{v("h1")} {v("h2")}]]', v("pairs")))
        tail_guard = call("Elixir.ListsProofsTest", "unzip_zip:requires", [v("xs"), v("ys")], truth)
        pleft = (f'[with-fact {proper(left)} [andalso-path ["left" "left"] {guard} [hypothesis]] '
                 f'[list-predicate-tail]]')
        pright = (f'[with-fact {proper(right)} [andalso-path ["left" "right"] {guard} [hypothesis]] '
                  f'[list-predicate-tail]]')
        result = (f'[exists-integer "tail_size" [and {proper(v("xs"))} [and {proper(v("ys"))} '
                  f'[and {length(v("xs"), v("tail_size"))} '
                  f'[and {length(v("ys"), v("tail_size"))} [and {tail_guard} {zipped}]]]]]]')
        goal = f'[implies {guard} [implies {rec} {result}]]'
        tail_size = '[ev-add [ev-var "shared_size"] [ev-int "-1"]]'
        tail_guard_proof = (f'[with-list-length "xs" {tail_size} [length-cons-tail {v("h1")} [hypothesis]] '
                            f'[with-list-length "ys" {tail_size} [length-cons-tail {v("h2")} [hypothesis]] '
                            f'[with-fact {proper(v("xs"))} {pleft} [with-fact {proper(v("ys"))} '
                            f'{pright} [evaluate-known]]]]]')
        proof = (f'[intro [intro [with-equal-guard-lengths {guard} "shared_size" [hypothesis] '
                 f'[exists-integer-intro {tail_size} [and-intro {pleft} [and-intro {pright} '
                 f'[and-intro [length-cons-tail {v("h1")} [hypothesis]] '
                 f'[and-intro [length-cons-tail {v("h2")} [hypothesis]] '
                 f'[and-intro {tail_guard_proof} [with-fact {rec} [hypothesis] '
                 f'[evaluate-known]]]]]]]]]]]')
        refs = '[["h1" bound] ["h2" bound] ["xs" bound] ["ys" bound] ["pairs" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} {proof})', 'true')
        # Shape, purity, dispatcher, bind shadowing and equality are all part
        # of the checked guard, not assumptions supplied by the certificate.
        mutations = []
        def changed():
            new = copy.deepcopy(request)
            return new, next(e for f in new["files"] for e in f["contents"]
                             if e.get("name") == "unzip_zip:requires")
        for kind in ("operator", "wrong-term", "shadow", "parameter-shadow", "swapped-equality",
                     "wrong-dispatcher", "catch", "impure", "missing-bind", "malformed-body"):
            new, entry = changed()
            first = entry["body"]["right"]
            second = first["body"]
            if kind == "operator":
                second["body"]["name"] = "=="
            elif kind == "wrong-term":
                second["computation"]["args"][0]["name"] = 0
            elif kind == "shadow":
                second["vars"][0]["name"] = first["vars"][0]["name"]
            elif kind == "parameter-shadow":
                first["vars"][0]["name"] = entry["params"][0]["name"]
            elif kind == "swapped-equality":
                second["body"]["args"].reverse()
            elif kind == "wrong-dispatcher":
                first["computation"]["module"] = "Erlang.lists"
            elif kind == "catch":
                entry["body"]["right"] = {"kind": "try", "body": first, "span": []}
            elif kind == "impure":
                entry["purity"] = "impure"
            elif kind == "malformed-body":
                entry["body"] = None
            else:
                del second["body"]
            mutations.append(new)
        for changed_request in mutations:
            changed_fs = '[' + ' '.join(map(data, changed_request["files"][:-1])) + ']'
            self.check(f'(sj.check-context {changed_fs} [validated-calls] {refs} [] {goal} {proof})', 'false')
        shadow = copy.deepcopy(request)
        shadow_definition = copy.deepcopy(next(
            e for f in shadow["files"] for e in f["contents"] if e.get("name") == "unzip_zip:requires"
        ))
        shadow_definition["name"] = "=:="
        shadow["files"].insert(-1, {"module": "Erlang.erlang", "contents": [shadow_definition]})
        shadow_fs = '[' + ' '.join(map(data, shadow["files"][:-1])) + ']'
        old = '"Elixir.ListsProofsTest" "unzip_zip:requires"'
        new = '"Erlang.erlang" "=:="'
        self.check(f'(sj.check-context {shadow_fs} [validated-calls] {refs} [] '
                   f'{goal.replace(old, new)} {proof.replace(old, new)})', 'false')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} '
                   f'{proof.replace(chr(34) + "shared_size" + chr(34), chr(34) + "xs" + chr(34))})', 'false')
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [] {goal} '
                   f'{proof.replace("[ev-int " + chr(34) + "-1" + chr(34) + "]", "[ev-int " + chr(34) + "1" + chr(34) + "]")})', 'false')

    @unittest.skipUnless(LEAD_LENGTH_RULES,
                         "requires lead's length-cons-tail and normalize rules")
    def test_original_unzip_zip_guarded_paired_induction(self):
        request, body = self.paired_unzip_zip_certificate()
        source = "(returns " + body.replace("[", "(").replace("]", ")") + ")\n"
        self.assertEqual((ROOT / "Shen/proofs/otp29_unzip_zip.sexp").read_text(), source)
        request["files"][-1]["contents"] = [
            entry for entry in request["files"][-1]["contents"] if entry["name"] == "unzip_zip"
        ]
        request["files"][-1]["contents"][0]["proof"]["source"] = source
        with tempfile.TemporaryDirectory(prefix="lynx-unzip-original-") as directory:
            fixture = Path(directory) / "request.json"
            fixture.write_text(json.dumps(request))
            command = [str(ROOT / "Shen/bin/lynx-shen"), "fixture", str(fixture),
                       "--out", str(Path(directory) / "evidence")]
            if os.environ.get("LYNX_SHEN_CHECKER"):
                command.extend(["--checker", os.environ["LYNX_SHEN_CHECKER"]])
            run = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        kernel = tk.KernelBoundaryTests()
        kernel.setUp()
        try:
            certificate = certificate_data(f'[returns {body}]')
            kernel.verified(request, certificate)
            mutated = copy.deepcopy(request)
            ensures = next(entry for file in mutated["files"] for entry in file["contents"]
                           if entry.get("name") == "unzip_zip:ensures")
            equality = ensures["body"]["body"]["body"]
            self.assertEqual(equality["name"], "=:=")
            equality["name"] = "=/="
            kernel.rejected(mutated, certificate)
        finally:
            kernel.tearDown()
        mutant_files = '[' + ' '.join(map(data, mutated["files"][:-1])) + ']'
        false_result = ('[returns "Elixir.ListsProofsTest" "unzip_zip:ensures" '
                        '[[ev-nil] [ev-nil]] [ev-atom "false"]]')
        self.check(f'(sj.check {mutant_files} [validated-calls] {false_result} [evaluate-known])', 'true')

    def paired_unzip_zip_certificate(self):
        request = json.loads((ROOT / "Shen/tests/fixtures/otp29_original_zip_laws.json").read_text())
        fs = '[' + ' '.join(map(data, request["files"][:-1])) + ']'
        _, _, _, bridge, bridge_proof = self.exact_projection_certificate()
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda h, t: f'[ev-cons {h} {t}]'
        tup = lambda a, b: f'[ev-tuple [{a} {b}]]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        nil, truth, fail = '[ev-nil]', '[ev-atom "true"]', '[ev-atom "fail"]'
        guard = lambda x, y: call("Elixir.ListsProofsTest", "unzip_zip:requires", [x, y], truth)
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], truth)
        r1 = lambda x, out: call("Erlang.lists", "reverse", [x], out)
        r2 = lambda x, acc, out: call("Erlang.lists", "reverse", [x, acc], out)
        zip3 = lambda x, y, out: call("Erlang.lists", "zip", [x, y, fail], out)
        unzip = lambda p, a, b, out: call("Erlang.lists", "unzip", [p, a, b], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        implies = lambda p, q: f'[implies {p} {q}]'
        both = lambda p, q: f'[and {p} {q}]'
        contract = lambda x, y, p: all_("a", all_("b", all_("la", all_("lb",
            implies(proper(v("a")), implies(proper(v("b")),
                implies(r2(v("a"), x, v("la")), implies(r2(v("b"), y, v("lb")),
                    unzip(p, v("a"), v("b"), tup(v("la"), v("lb")))))))))))
        relation = lambda x, y: ex("p", both(zip3(x, y, v("p")), contract(x, y, v("p"))))
        motive = lambda x, y: implies(guard(x, y), relation(x, y))
        goal = all_("xs", all_("ys", motive(v("xs"), v("ys"))))

        def use_bridge(arg, out):
            return (f'[apply {r2(arg, nil, out)} [apply {proper(arg)} '
                    f'[forall-elim-many {bridge} [{arg} {out}] [hypothesis]] [hypothesis]] [hypothesis]]')
        a0, b0, la0, lb0 = map(v, ("a0", "b0", "la0", "lb0"))
        base_contract = (f'[forall-intro "a0" [forall-intro "b0" [forall-intro "la0" [forall-intro "lb0" '
                         f'[intro [intro [intro [intro [with-fact {r1(a0, la0)} {use_bridge(a0, la0)} '
                         f'[with-fact {r1(b0, lb0)} {use_bridge(b0, lb0)} [evaluate-known]]]]]]]]]]]')
        nilnil = f'[intro [exists-intro {nil} [and-intro [evaluate-known] {base_contract}]]]'

        def length_mismatch(x, y, empty):
            g = guard(x, y)
            return (f'[intro [with-equal-guard-lengths {g} "size1" [hypothesis] '
                    f'[length-empty-contradiction {v("size1")} [hypothesis]]]]')

        nx = length_mismatch(nil, cons(v("hy"), v("ty")), nil)
        cn = length_mismatch(cons(v("hx"), v("tx")), nil, nil)
        bad_right = (f'[intro [apply {proper(v("y_case"))} [vacuous] '
                     f'[andalso-path ["left" "right"] '
                     f'{guard(cons(v("hx"), v("tx")), v("y_case"))} [hypothesis]]]]')

        x, y = cons(v("hx"), v("tx")), cons(v("hy"), v("ty"))
        tx, ty = v("tx"), v("ty")
        source, tail_guard = guard(x, y), guard(tx, ty)
        pl, pr = proper(x), proper(y)
        ptx = (f'[with-fact {pl} [andalso-path ["left" "left"] {source} [hypothesis]] '
               f'[list-predicate-tail]]')
        pty = (f'[with-fact {pr} [andalso-path ["left" "right"] {source} [hypothesis]] '
               f'[list-predicate-tail]]')
        size = '[ev-add [ev-var "shared_size"] [ev-int "-1"]]'
        get_tail_guard = (f'[with-equal-guard-lengths {source} "shared_size" [hypothesis] '
                          f'[with-list-length "tx" {size} [length-cons-tail {v("hx")} [hypothesis]] '
                          f'[with-list-length "ty" {size} [length-cons-tail {v("hy")} [hypothesis]] '
                          f'[with-fact {proper(tx)} {ptx} [with-fact {proper(ty)} {pty} '
                          f'[evaluate-known]]]]]]')
        ih = all_("ys", motive(tx, v("ys")))
        get_ih = (f'[apply {tail_guard} [forall-elim {ih} {ty} [hypothesis]] {get_tail_guard}]')
        p = v("tail_pairs")
        tail_zip = zip3(tx, ty, p)
        tail_contract = contract(tx, ty, p)
        output = cons(tup(v("hx"), v("hy")), p)
        zip_proof = f'[with-fact {tail_zip} [and-left {tail_contract} [hypothesis]] [evaluate-known]]'
        a, b, la, lb = map(v, ("a1", "b1", "la1", "lb1"))
        aa, bb = cons(v("hx"), a), cons(v("hy"), b)
        ra, rb = r2(a, x, la), r2(b, y, lb)
        tail_contract_proof = f'[and-right {tail_zip} [hypothesis]]'
        selected = f'[forall-elim-many {tail_contract} [{aa} {bb} {la} {lb}] {tail_contract_proof}]'
        good_a = f'[with-fact {proper(a)} [hypothesis] [evaluate-known]]'
        good_b = f'[with-fact {proper(b)} [hypothesis] [evaluate-known]]'
        reverse_a = f'[with-fact {ra} [hypothesis] [evaluate-known]]'
        reverse_b = f'[with-fact {rb} [hypothesis] [evaluate-known]]'
        tail_unzip = unzip(p, aa, bb, tup(la, lb))
        get_unzip = (f'[apply {r2(bb, ty, lb)} [apply {r2(aa, tx, la)} '
                     f'[apply {proper(bb)} [apply {proper(aa)} {selected} {good_a}] {good_b}] '
                     f'{reverse_a}] {reverse_b}]')
        whole_contract = (f'[forall-intro "a1" [forall-intro "b1" [forall-intro "la1" [forall-intro "lb1" '
                          f'[intro [intro [intro [intro [with-fact {tail_unzip} {get_unzip} '
                          f'[evaluate-known]]]]]]]]]]')
        conscons = (f'[intro [exists-elim {relation(tx, ty)} "tail_pairs" {get_ih} '
                    f'[exists-intro {output} [and-intro {zip_proof} {whole_contract}]]]]')
        inner_nil = f'[induct-list "hy" "ty" {nilnil} {nx} [vacuous]]'
        inner_cons = (f'[forall-intro "ys_current" [forall-elim '
                      f'{all_("y_case", motive(x, v("y_case")))} {v("ys_current")} '
                      f'[induct-list "hy" "ty" {cn} {conscons} {bad_right}]]]')
        induction = f'[induct-list "hx" "tx" {inner_nil} {inner_cons} [forall-intro "ys_other" [vacuous]]]'
        proof = f'[with-aux {bridge} {bridge_proof} {induction}]'
        self.check(f'(sj.check-context {fs} [validated-calls] [] [{bridge}] '
                   f'{motive(nil, nil)} {nilnil})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [["hy" bound] ["ty" bound]] [{bridge}] '
                   f'{motive(nil, cons(v("hy"), v("ty")))} {nx})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [["hx" bound] ["tx" bound]] [{bridge}] '
                   f'{motive(cons(v("hx"), v("tx")), nil)} {cn})', 'true')
        refs = '[["hx" bound] ["tx" bound] ["hy" bound] ["ty" bound]]'
        self.check(f'(sj.check-context {fs} [validated-calls] {refs} [{ih} {bridge}] '
                   f'{motive(x, y)} {conscons})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] '
                   f'[["hx" bound] ["tx" bound] ["y_case" nonlist]] [{bridge}] '
                   f'{motive(x, v("y_case"))} {bad_right})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [] [{bridge}] '
                   f'{all_("ys", motive(nil, v("ys")))} {inner_nil})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [["hx" bound] ["tx" bound]] '
                   f'[{ih} {bridge}] {all_("ys", motive(x, v("ys")))} {inner_cons})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [["xs" nonlist]] [{bridge}] '
                   f'{all_("ys", motive(v("xs"), v("ys")))} [forall-intro "ys_other" [vacuous]])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        orig_x, orig_y, witness = v("xs"), v("ys"), v("paired_result")
        orig_guard = guard(orig_x, orig_y)
        orig_relation = relation(orig_x, orig_y)
        orig_zip3 = zip3(orig_x, orig_y, witness)
        orig_contract = contract(orig_x, orig_y, witness)
        zip2 = call("Erlang.lists", "zip", [orig_x, orig_y], witness)
        orig_tuple = tup(orig_x, orig_y)
        orig_unzip = unzip(witness, nil, nil, orig_tuple)
        instantiate = (f'[forall-elim-many {orig_contract} [{nil} {nil} {orig_x} {orig_y}] '
                       f'[and-right {orig_zip3} [hypothesis]]]')
        obtain_unzip = (f'[apply {r2(nil, orig_y, orig_y)} [apply {r2(nil, orig_x, orig_x)} '
                        f'[apply {proper(nil)} [apply {proper(nil)} {instantiate} [evaluate-known]] '
                        f'[evaluate-known]] [evaluate-known]] [evaluate-known]]')
        obtain_zip2 = f'[with-fact {orig_zip3} [and-left {orig_contract} [hypothesis]] [evaluate-known]]'
        obtain_relation = (f'[apply {orig_guard} [forall-elim-many {goal} [{orig_x} {orig_y}] '
                           f'[hypothesis]] [hypothesis]]')
        original_body = (f'[with-aux {goal} {proof} [intro [exists-elim {orig_relation} "paired_result" '
                         f'{obtain_relation} [with-fact {zip2} {obtain_zip2} '
                         f'[with-fact {orig_unzip} {obtain_unzip} [evaluate-known]]]]]]')
        original_ensures = call("Elixir.ListsProofsTest", "unzip_zip:ensures", [orig_x, orig_y], truth)
        self.check(f'(sj.check-context {fs} [validated-calls] [["xs" bound] ["ys" bound]] [] '
                   f'[implies {orig_guard} {original_ensures}] {original_body})', 'true')
        return request, original_body

    def first_projection_certificate(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        fs = '[' + ' '.join(map(data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        rev = lambda x, y: call("Erlang.lists", "reverse", [x], y)
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        implies = lambda p, q: f'[implies {p} {q}]'
        conj = lambda p, q: f'[and {p} {q}]'
        rev_total = all_("z", implies(proper(v("z")), ex("r", rev(v("z"), v("r")))))
        relation = lambda xs, a, b, c: ex("l", ex("r", ex("s", conj(
            unzip(xs, a, b, tup(v("l"), v("r"))),
            unzip(xs, a, c, tup(v("l"), v("s")))))))
        accumulators = lambda xs: all_("a", all_("b", all_("c",
            implies(proper(v("a")), implies(proper(v("b")), implies(proper(v("c")),
                    relation(xs, v("a"), v("b"), v("c"))))))))
        motive = lambda xs: implies(pairs(xs), accumulators(xs))
        general = all_("xs", motive(v("xs")))

        def get_reverse(arg):
            e = ex("r", rev(arg, v("r")))
            p = (f'[apply {proper(arg)} [forall-elim {rev_total} {arg} [hypothesis]] '
                 f'[hypothesis]]')
            return e, p

        ra, pa = get_reverse(v("aa"))
        rb, pb = get_reverse(v("bb"))
        rc, pc = get_reverse(v("cc"))
        fa, fb, fc = rev(v("aa"), v("va")), rev(v("bb"), v("vb")), rev(v("cc"), v("vc"))
        build_base = (f'[exists-intro {v("va")} [exists-intro {v("vb")} [exists-intro {v("vc")} '
                      f'[with-fact {fa} [hypothesis] [with-fact {fb} [hypothesis] '
                      f'[with-fact {fc} [hypothesis] [and-intro [evaluate-known] [evaluate-known]]]]]]]]')
        nil = (f'[intro [forall-intro "aa" [forall-intro "bb" [forall-intro "cc" [intro [intro [intro '
               f'[exists-elim {ra} "va" {pa} [exists-elim {rb} "vb" {pb} '
               f'[exists-elim {rc} "vc" {pc} {build_base}]]]]]]]]]]')

        tail = v("tail")
        ca, cb, cc = cons(v("x"), v("aa")), cons(v("y"), v("bb")), cons(v("y"), v("cc"))
        ih = (f'[forall-elim-many {accumulators(tail)} [{ca} {cb} {cc}] '
              f'[apply {pairs(tail)} [hypothesis] [pair-list-predicate-tail]]]')
        present = lambda name: f'[with-fact {proper(v(name))} [hypothesis] [evaluate-known]]'
        rec = (f'[apply {proper(cc)} [apply {proper(cb)} [apply {proper(ca)} {ih} '
               f'{present("aa")}] {present("bb")}] {present("cc")}]')
        e1 = relation(tail, ca, cb, cc)
        e2 = ex("r", ex("s", conj(
            unzip(tail, ca, cb, tup(v("vl"), v("r"))),
            unzip(tail, ca, cc, tup(v("vl"), v("s"))))))
        e3 = ex("s", conj(unzip(tail, ca, cb, tup(v("vl"), v("vr"))),
                           unzip(tail, ca, cc, tup(v("vl"), v("s")))))
        f1 = unzip(tail, ca, cb, tup(v("vl"), v("vr")))
        f2 = unzip(tail, ca, cc, tup(v("vl"), v("vs")))
        build = (f'[exists-intro {v("vl")} [exists-intro {v("vr")} [exists-intro {v("vs")} '
                 f'[with-fact {f1} [and-left {f2} [hypothesis]] '
                 f'[with-fact {f2} [and-right {f1} [hypothesis]] '
                 f'[and-intro [evaluate-known] [evaluate-known]]]]]]]')
        pair_case = (f'[intro [forall-intro "aa" [forall-intro "bb" [forall-intro "cc" [intro [intro [intro '
                     f'[exists-elim {e1} "vl" {rec} [exists-elim {e2} "vr" [hypothesis] '
                     f'[exists-elim {e3} "vs" [hypothesis] {build}]]]]]]]]]]')
        step = f'[cases-pair "head" "x" "y" {pair_case} [vacuous]]'
        induction = f'[induct-list "head" "tail" {nil} {step} [vacuous]]'
        conditional = implies(rev_total, general)
        self.check(f'(sj.check-context {fs} [validated-calls] [] [{rev_total}] '
                   f'{motive("[ev-nil]")} {nil})', 'true')
        pair_head = tup(v("x"), v("y"))
        self.check(f'(sj.check-context {fs} [validated-calls] '
                   f'[["x" bound] ["y" bound] ["tail" bound]] [{motive(tail)} {rev_total}] '
                   f'{motive(cons(pair_head, tail))} {pair_case})', 'true')
        self.check(f'(sj.check-context {fs} [validated-calls] [["head" bound] ["tail" bound]] '
                   f'[{motive(tail)} {rev_total}] {motive(cons(v("head"), tail))} {step})', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {conditional} [intro {induction}])', 'true')

        _, reverse_one, reverse_one_proof = self.reverse_one_certificate()
        source = ex("out", rev(v("z1"), v("out")))
        obtain = (f'[apply {proper(v("z1"))} [forall-elim {reverse_one} {v("z1")} '
                  f'[hypothesis]] [hypothesis]]')
        discharge = (f'[forall-intro "z1" [intro [exists-elim {source} "r1" {obtain} '
                     f'[exists-intro {v("r1")} [hypothesis]]]]]')
        proof = (f'[with-aux {reverse_one} {reverse_one_proof} '
                 f'[apply {rev_total} [intro {induction}] {discharge}]]')
        self.check(f'(sj.check {fs} [validated-calls] {general} {proof})', 'true')
        mutated = general.replace(tup(v("l"), v("s")), tup(v("s"), v("l")))
        self.assertNotEqual(general, mutated)
        self.check(f'(sj.check {fs} [validated-calls] {mutated} {proof})', 'false')

        # Concrete counterexample to that mutation: one pair has unequal fields.
        example = cons(tup('[ev-atom "first"]', '[ev-atom "second"]'), '[ev-nil]')
        first_list = cons('[ev-atom "first"]', '[ev-nil]')
        second_list = cons('[ev-atom "second"]', '[ev-nil]')
        expected = unzip(example, '[ev-nil]', '[ev-nil]', tup(first_list, second_list))
        wrong = unzip(example, '[ev-nil]', '[ev-nil]', tup(second_list, first_list))
        self.check(f'(sj.check {fs} [validated-calls] {expected} [evaluate-known])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {wrong} [evaluate-known])', 'false')
        return fs, general, proof

    def test_first_projection_independent_of_second_accumulator(self):
        self.first_projection_certificate()

    def scoped_first_projection_certificate(self):
        fs, general, general_proof = self.first_projection_certificate()
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        implies = lambda p, q: f'[implies {p} {q}]'
        conj = lambda p, q: f'[and {p} {q}]'
        nil = '[ev-nil]'
        relation = lambda xs, a, b, c: ex("l", ex("r", ex("s", conj(
            unzip(xs, a, b, tup(v("l"), v("r"))),
            unzip(xs, a, c, tup(v("l"), v("s")))))))
        accumulators = lambda xs: all_("a", all_("b", all_("c",
            implies(proper(v("a")), implies(proper(v("b")), implies(proper(v("c")),
                    relation(xs, v("a"), v("b"), v("c"))))))))
        target = all_("input", implies(pairs(v("input")), all_("other",
            implies(proper(v("other")), relation(v("input"), nil, nil, v("other"))))))
        instantiated = (f'[forall-elim-many {accumulators(v("input1"))} [{nil} {nil} {v("other1")}] '
                        f'[apply {pairs(v("input1"))} '
                        f'[forall-elim {general} {v("input1")} [hypothesis]] [hypothesis]]]')
        apply_accs = (f'[apply {proper(v("other1"))} '
                      f'[apply {proper(nil)} [apply {proper(nil)} {instantiated} [evaluate-known]] '
                      f'[evaluate-known]] [hypothesis]]')
        proof = (f'[with-aux {general} {general_proof} '
                 f'[forall-intro "input1" [intro [forall-intro "other1" [intro {apply_accs}]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {target} {proof})', 'true')

        # The first field stays [first], while the second really changes.
        items = cons(tup('[ev-atom "first"]', '[ev-atom "second"]'), nil)
        first = cons('[ev-atom "first"]', nil)
        old = cons('[ev-atom "old"]', nil)
        new = cons('[ev-atom "new"]', nil)
        old_result = tup(first, cons('[ev-atom "old"]', cons('[ev-atom "second"]', nil)))
        new_result = tup(first, cons('[ev-atom "new"]', cons('[ev-atom "second"]', nil)))
        self.check(f'(sj.check {fs} [validated-calls] '
                   f'{unzip(items, nil, old, old_result)} [evaluate-known])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] '
                   f'{unzip(items, nil, new, new_result)} [evaluate-known])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] '
                   f'{unzip(items, nil, new, old_result)} [evaluate-known])', 'false')
        return fs, target, proof

    def test_scoped_first_projection_corresponds_to_worker(self):
        self.scoped_first_projection_certificate()

    def test_reverse_extension_with_arbitrary_list_and_tail(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        fs = '[' + ' '.join(map(data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        rev = lambda xs, acc, out: (f'[returns "Erlang.lists" "reverse" '
                                    f'[{xs} {acc}] {out}]')
        premise = rev(v("xs"), cons(v("h"), v("acc")), v("out"))
        result = rev(cons(v("h"), v("xs")), v("acc"), v("out"))
        goal = (f'[forall "xs" [forall "h" [forall "acc" [forall "out" '
                f'[implies {premise} {result}]]]]]')
        fact = rev(v("list1"), cons(v("head1"), v("tail1")), v("result1"))
        proof = ('[forall-intro "list1" [forall-intro "head1" '
                 '[forall-intro "tail1" [forall-intro "result1" '
                 f'[intro [with-fact {fact} [hypothesis] [evaluate-known]]]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        wrong = goal.replace(cons(v("h"), v("xs")), cons(v("acc"), v("xs")))
        self.assertNotEqual(goal, wrong)
        self.check(f'(sj.check {fs} [validated-calls] {wrong} {proof})', 'false')
        # At xs = [], head and tail are distinct atoms, so the mutation is false.
        empty = '[ev-nil]'
        head, tail = '[ev-atom "head"]', '[ev-atom "tail"]'
        actual = rev(cons(head, empty), tail, cons(head, tail))
        mutated = rev(cons(tail, empty), tail, cons(head, tail))
        self.check(f'(sj.check {fs} [validated-calls] {actual} [evaluate-known])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {mutated} [evaluate-known])', 'false')

    def reverse_append_certificate(self):
        files = json.loads((ROOT / "Shen/tests/fixtures/otp29_unzip_workers.json").read_text())
        fs = '[' + ' '.join(map(data, files)) + ']'
        v = lambda n: f'[ev-var "{n}"]'
        cons = lambda x, xs: f'[ev-cons {x} {xs}]'
        proper = lambda xs: (f'[returns "Elixir.ListsProofsTest" "proper_list" '
                             f'[{xs}] [ev-atom "true"]]')
        append = lambda xs, ys, out: f'[returns "Erlang.erlang" "++" [{xs} {ys}] {out}]'
        reverse = lambda xs, acc, out: f'[returns "Erlang.lists" "reverse" [{xs} {acc}] {out}]'
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        impl = lambda p, q: f'[implies {p} {q}]'
        and_ = lambda p, q: f'[and {p} {q}]'
        comp = lambda rest, mid, whole, acc: all_("result", impl(
            reverse(rest, mid, v("result")), reverse(whole, acc, v("result"))))
        relation = lambda prefix, rest, acc: ex("whole", ex("mid", and_(
            append(prefix, rest, v("whole")),
            and_(reverse(prefix, acc, v("mid")), comp(rest, v("mid"), v("whole"), acc)))))
        generalized = lambda prefix: all_("rest", all_("acc",
            relation(prefix, v("rest"), v("acc"))))
        motive = lambda prefix: impl(proper(prefix), generalized(prefix))
        goal = all_("prefix", motive(v("prefix")))

        base = ('[intro [forall-intro "rest0" [forall-intro "acc0" '
                f'[exists-intro {v("rest0")} [exists-intro {v("acc0")} '
                '[and-intro [evaluate-known] [and-intro [evaluate-known] '
                '[forall-intro "result0" [intro [hypothesis]]]]]]]]]]')
        tail, rest, acc = v("tail"), v("rest1"), v("acc1")
        shifted = cons(v("head"), acc)
        tail_relation = relation(tail, rest, shifted)
        specialize = (f'[forall-elim-many {generalized(tail)} [{rest} {shifted}] '
                      f'[apply {proper(tail)} [hypothesis] [list-predicate-tail]]]')
        tail_append = append(tail, rest, v("whole1"))
        tail_reverse = reverse(tail, shifted, v("mid1"))
        tail_comp = comp(rest, v("mid1"), v("whole1"), shifted)
        tail_inner = and_(tail_reverse, tail_comp)
        after_whole = ex("mid", and_(tail_append,
            and_(reverse(tail, shifted, v("mid")), comp(rest, v("mid"), v("whole1"), shifted))))
        get_append = f'[and-left {tail_inner} [hypothesis]]'
        get_reverse = f'[and-left {tail_comp} [and-right {tail_append} [hypothesis]]]'
        get_comp = f'[and-right {tail_reverse} [and-right {tail_append} [hypothesis]]]'
        suffix_return = reverse(rest, v("mid1"), v("result1"))
        whole_tail_return = reverse(v("whole1"), shifted, v("result1"))
        obtain_return = (f'[apply {suffix_return} '
                         f'[forall-elim {tail_comp} {v("result1")} {get_comp}] [hypothesis]]')
        last = (f'[forall-intro "result1" [intro [with-fact {whole_tail_return} '
                f'{obtain_return} [evaluate-known]]]]')
        body = (f'[exists-intro {cons(v("head"), v("whole1"))} [exists-intro {v("mid1")} '
                f'[and-intro [with-fact {tail_append} {get_append} [evaluate-known]] '
                f'[and-intro [with-fact {tail_reverse} {get_reverse} [evaluate-known]] {last}]]]]')
        step = (f'[intro [forall-intro "rest1" [forall-intro "acc1" '
                f'[exists-elim {tail_relation} "whole1" {specialize} '
                f'[exists-elim {after_whole} "mid1" [hypothesis] {body}]]]]]')
        proof = f'[induct-list "head" "tail" {base} {step} [vacuous]]'
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        wrong_comp = all_("result", impl(
            reverse(v("rest"), v("mid"), v("result")),
            reverse(v("whole"), v("rest"), v("result"))))
        correct_comp = comp(v("rest"), v("mid"), v("whole"), v("acc"))
        mutated = goal.replace(correct_comp, wrong_comp)
        self.assertNotEqual(goal, mutated)
        self.check(f'(sj.check {fs} [validated-calls] {mutated} {proof})', 'false')
        empty, atom = '[ev-nil]', '[ev-atom "accumulator"]'
        self.check(f'(sj.check {fs} [validated-calls] {reverse(empty, atom, atom)} [evaluate-known])', 'true')
        self.check(f'(sj.check {fs} [validated-calls] {reverse(empty, empty, atom)} [evaluate-known])', 'false')
        return fs, goal, proof

    def test_reverse_append_composition_with_arbitrary_rest_and_accumulator(self):
        self.reverse_append_certificate()

    def test_scoped_projection_feeds_reverse_append_composition(self):
        fs, projection, projection_proof = self.scoped_first_projection_certificate()
        _, composition, composition_proof = self.reverse_append_certificate()
        v = lambda n: f'[ev-var "{n}"]'
        tup = lambda x, y: f'[ev-tuple [{x} {y}]]'
        call = lambda m, n, args, out: f'[returns "{m}" "{n}" [{" ".join(args)}] {out}]'
        proper = lambda x: call("Elixir.ListsProofsTest", "proper_list", [x], '[ev-atom "true"]')
        pairs = lambda x: call("Elixir.ListsProofsTest", "pair_list", [x], '[ev-atom "true"]')
        unzip = lambda xs, a, b, out: call("Erlang.lists", "unzip", [xs, a, b], out)
        append = lambda xs, ys, out: call("Erlang.erlang", "++", [xs, ys], out)
        reverse = lambda xs, acc, out: call("Erlang.lists", "reverse", [xs, acc], out)
        ex = lambda n, p: f'[exists "{n}" {p}]'
        all_ = lambda n, p: f'[forall "{n}" {p}]'
        impl = lambda p, q: f'[implies {p} {q}]'
        both = lambda p, q: f'[and {p} {q}]'
        nil = '[ev-nil]'
        comp = lambda rest, mid, whole, acc: all_("result", impl(
            reverse(rest, mid, v("result")), reverse(whole, acc, v("result"))))
        rel = lambda prefix, rest, acc: ex("whole", ex("mid", both(
            append(prefix, rest, v("whole")),
            both(reverse(prefix, acc, v("mid")), comp(rest, v("mid"), v("whole"), acc)))))
        project = lambda xs, other: ex("l", ex("r", ex("s", both(
            unzip(xs, nil, nil, tup(v("l"), v("r"))),
            unzip(xs, nil, other, tup(v("l"), v("s")))))))
        combined = lambda xs, other, prefix, acc: ex("l", ex("r", ex("s", both(
            unzip(xs, nil, nil, tup(v("l"), v("r"))),
            both(unzip(xs, nil, other, tup(v("l"), v("s"))),
                 rel(prefix, v("l"), acc))))))
        goal = all_("src", impl(pairs(v("src")), all_("other", impl(proper(v("other")),
            all_("pref", impl(proper(v("pref")), all_("accum",
                combined(v("src"), v("other"), v("pref"), v("accum")))))))))
        inp, other, pref, acc = v("src1"), v("other1"), v("pref1"), v("accum1")
        projection_tail = all_("other", impl(proper(v("other")), project(inp, v("other"))))
        get_project = (f'[apply {proper(other)} '
                       f'[forall-elim {projection_tail} {other} '
                       f'[apply {pairs(inp)} [forall-elim {projection} {inp} [hypothesis]] [hypothesis]]] '
                       f'[hypothesis]]')
        comp_tail = all_("rest", all_("acc", rel(pref, v("rest"), v("acc"))))
        get_comp = (f'[forall-elim-many {comp_tail} [{v("p")} {acc}] '
                    f'[apply {proper(pref)} [forall-elim {composition} {pref} [hypothesis]] [hypothesis]]]')
        f1 = unzip(inp, nil, nil, tup(v("p"), v("q")))
        f2 = unzip(inp, nil, other, tup(v("p"), v("r1")))
        project2 = ex("r", ex("s", both(
            unzip(inp, nil, nil, tup(v("p"), v("r"))),
            unzip(inp, nil, other, tup(v("p"), v("s"))))))
        project3 = ex("s", both(f1, unzip(inp, nil, other, tup(v("p"), v("s")))))
        body = (f'[exists-intro {v("p")} [exists-intro {v("q")} [exists-intro {v("r1")} '
                f'[and-intro [and-left {f2} [hypothesis]] '
                f'[and-intro [and-right {f1} [hypothesis]] {get_comp}]]]]]')
        proof = (f'[with-aux {projection} {projection_proof} [with-aux {composition} {composition_proof} '
                 f'[forall-intro "src1" [intro [forall-intro "other1" [intro '
                 f'[forall-intro "pref1" [intro [forall-intro "accum1" '
                 f'[exists-elim {project(inp, other)} "p" {get_project} '
                 f'[exists-elim {project2} "q" [hypothesis] '
                 f'[exists-elim {project3} "r1" [hypothesis] {body}]]]]]]]]]]]]')
        self.check(f'(sj.check {fs} [validated-calls] {goal} {proof})', 'true')
        wrong = goal.replace(tup(v("l"), v("s")), tup(v("s"), v("l")))
        self.assertNotEqual(goal, wrong)
        self.check(f'(sj.check {fs} [validated-calls] {wrong} {proof})', 'false')


if __name__ == "__main__":
    unittest.main()
