"""Executable checks of the isolated, lexically scoped return judgment."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from Shen.tests.test_kernel import MODULES, definition, fixture, integer, json_data, remote, returned, atom, sexp, var
ROOT = Path(__file__).resolve().parents[2]
HOST = Path(os.environ.get("LYNX_SHEN_HOST", ROOT / "Shen/.tools/shen-jit/build/shen-jit"))
SOURCES = tuple(Path(module).stem for module in MODULES)


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class ReturnJudgmentTests(unittest.TestCase):
    def check(self, expression, expected):
        command = [str(HOST), "eval", "-q"]
        for name in SOURCES:
            command += ["-l", str(ROOT / "Shen/shen" / (name + ".shen"))]
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / "check.shen"
            script.write_text("(do (set *hush* false) (pr " + expression + "))")
            # A composed certificate can exceed Linux's per-argument limit.
            command += ["-l", str(script)]
            result = subprocess.run(command, text=True, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        output = result.stdout.strip().splitlines()
        self.assertEqual(output[0], expected)

    def test_map_witnesses_have_distinct_literal_keys_and_scoped_values(self):
        self.check('(sj.valid-value? [ev-map [[[ev-atom "a"] [ev-var "x"]]'
                   ' [[ev-atom "b"] [ev-int "1"]]]] ["x"])', 'true')
        self.check('(sj.valid-value? [ev-map [[[ev-atom "a"] [ev-var "x"]]'
                   ' [[ev-atom "a"] [ev-int "1"]]]] ["x"])', 'false')
        self.check('(sj.valid-value? [ev-map [[[ev-var "x"] [ev-int "1"]]]] ["x"])', 'false')
        self.check('(sj.valid-value? [ev-map [[[ev-atom "a"] [ev-var "x"]]]] [])', 'false')

    def test_binary_literal_witnesses_require_canonical_aligned_bytes(self):
        self.check('(sj.valid-value? [ev-bitstring ["0" "255"] "0"] [])', 'true')
        self.check('(sj.valid-value? [ev-bitstring [] "0"] [])', 'true')
        for invalid in ('["00"] "0"', '["-1"] "0"', '["256"] "0"',
                        '[7] "0"', '["255"] "7"', 'not-a-list "0"'):
            with self.subTest(invalid=invalid):
                self.check(f'(sj.valid-value? [ev-bitstring {invalid}] [])', 'false')

    def test_binary_refinement_requires_a_checked_guard(self):
        binary = '[returns "Erlang.erlang" "is_binary" [[ev-var "input"]] [ev-atom "true"]]'
        bitstring = '[returns "Erlang.erlang" "is_bitstring" [[ev-var "input"]] [ev-atom "true"]]'
        proof = '[forall-intro "x" [intro [with-binary "x" [hypothesis] [evaluate]]]]'
        for guard, expected in ((binary, 'true'), (bitstring, 'false')):
            self.check(
                f'(sj.check [] [validated-calls] [forall "input" [implies {guard} {bitstring}]] {proof})',
                expected,
            )

    def test_symbolic_byte_prefix_preserves_the_aligned_tail(self):
        integer_segment = {
            "type": "integer", "size": integer(8), "unit": 1,
            "signed": False, "endian": "big", "value": integer(65), "span": [],
        }
        tail_segment = {
            "type": "binary", "size": atom("all"), "unit": 8,
            "signed": False, "endian": "big", "value": var(0), "span": [],
        }
        expected = '[ev-var [byte-prefix ["65"] [ev-var "tail"]]]'
        first = {**integer_segment, "value": var(1)}
        final = {**tail_segment, "value": var(2)}
        with tempfile.NamedTemporaryFile(mode="w") as data:
            mismatched = {**integer_segment, "value": integer(66)}
            word = {**first, "size": integer(16), "endian": "little"}
            sextet = {**first, "size": integer(6)}
            remainder = {**first, "size": integer(2), "value": var(3)}
            cases = [[integer_segment, tail_segment], [first, final], [mismatched, final],
                     [word, final], [sextet, remainder, final]]
            data.write(sexp(json_data(cases)))
            data.flush()
            elements = f'(sr.array (lj.decode-json (sd.read "{data.name}")))'
            self.check(
                f'(let Cases {elements} Prefix (sr.array (hd Cases)) '
                'Pattern (sr.array (hd (tl Cases))) Mismatch (sr.array (hd (tl (tl Cases)))) '
                'Word (sr.array (hd (tl (tl (tl Cases))))) '
                'Split (sr.array (hd (tl (tl (tl (tl Cases)))))) '
                f'(and (= (sc.eval-bitstring-constructor Prefix [[[num "0"] [ev-var "tail"]]] [["tail" binary]]) '
                f'[ok {expected}]) '
                '(and (= (st.match-byte-prefix Pattern ["65"] [ev-var "tail"]) '
                '[matched [[[num "1"] [ev-int "65"]] [[num "2"] [ev-var "tail"]]]]) '
                '(and (= (st.match-byte-prefix Mismatch ["65"] [ev-var "tail"]) no) '
                '(and (= (st.match-byte-prefix [(hd Pattern)] ["65"] [ev-var "tail"]) unknown) '
                '(and (= (st.match-byte-prefix Word ["65" "1"] [ev-var "tail"]) '
                '[matched [[[num "1"] [ev-int "321"]] [[num "2"] [ev-var "tail"]]]]) '
                '(and (= (st.match-byte-prefix Word ["65"] [ev-var "tail"]) unknown) '
                '(= (st.match-byte-prefix Split ["65"] [ev-var "tail"]) '
                '[matched [[[num "1"] [ev-int "16"]] [[num "3"] [ev-int "1"]] '
                '[[num "2"] [ev-var "tail"]]]]))))))))',
                'true',
            )

    def test_binary_induction_checks_empty_step_and_nonbinary_cases(self):
        goal = ('[forall "input" [returns "Erlang.erlang" "is_boolean" '
                '[[ev-var "input"]] [ev-atom "false"]]]')
        # Restrict the conclusion to binary inputs; boolean atoms still
        # inhabit the nonbinary case.
        guard = '[returns "Erlang.erlang" "is_binary" [[ev-var "input"]] [ev-atom "true"]]'
        result = ('[returns "Erlang.erlang" "is_bitstring" '
                  '[[ev-var "input"]] [ev-atom "true"]]')
        guarded = f'[forall "input" [implies {guard} {result}]]'
        proof = '[induct-binary "tail" [intro [evaluate]] [intro [evaluate]] [vacuous]]'
        for statement, certificate, expected in (
            (guarded, proof, 'true'),
            (goal, proof, 'false'),
            (guarded, proof.replace('"tail"', '"input"'), 'false'),
            (guarded, proof.replace('[vacuous]', '[intro [evaluate]]'), 'false'),
        ):
            self.check(f'(sj.check [] [validated-calls] {statement} {certificate})', expected)

    def test_aligned_prefix_size_keeps_the_suffix_measure(self):
        binary = '[[ev-var [byte-prefix ["65" "1"] [ev-var "tail"]]]]'
        self.check(
            f'(let Scope [["tail" binary]] '
            f'Bytes (sr.builtin "byte_size" {binary} Scope) '
            f'Bits (sr.builtin "bit_size" {binary} Scope) '
            '(and (= Bytes [ok [ev-add [ev-var [bitstring-measure "byte_size" "tail"]] [ev-int "2"]]]) '
            '(and (= (sn.integer-expression-cut (hd (tl Bits)) "16" Scope) at-least) '
            '(= (sn.integer-expression-cut (hd (tl Bits)) "17" Scope) unknown))))',
            'true',
        )

    def test_symbolic_aligned_accumulator_extension(self):
        head = '[ok [ev-var "acc"]]'
        block = '[ok [ev-bitstring ["65" "66"] "0"]]'
        value = '[ev-var [byte-suffix [ev-var "acc"] ["65" "66"]]]'
        self.check(f'(= (sc.join-symbolic-byte-suffix {head} {block}) [ok {value}])', 'true')
        self.check(f'(= (sc.join-symbolic-byte-suffix [ok {value}] [ok [ev-bitstring ["67"] "0"]]) '
                   '[ok [ev-var [byte-suffix [ev-var "acc"] ["65" "66" "67"]]]])', 'true')
        self.check(f'(= (sc.join-symbolic-byte-suffix {head} [ok [ev-bitstring ["128"] "1"]]) missing)',
                   'true')
        self.check(f'(= (sr.builtin "byte_size" [{value}] [["acc" binary]]) '
                   '[ok [ev-add [ev-var [bitstring-measure "byte_size" "acc"]] [ev-int "2"]]])',
                   'true')
        self.check(f'(sj.valid-value-in-scope? {value} [["acc" binary]])', 'true')
        self.check(f'(sj.valid-value-in-scope? {value} [["acc" bitstring]])', 'false')
        self.check('(sj.valid-value-in-scope? [ev-var [byte-suffix [ev-var "acc"] ["256"]]] '
                   '[["acc" binary]])', 'false')
        head_segment = {
            "type": "binary", "size": atom("all"), "unit": 8,
            "signed": False, "endian": "big", "value": var(0), "span": [],
        }
        block_segment = {
            "type": "integer", "size": integer(16), "unit": 1,
            "signed": False, "endian": "big", "value": integer(0x4142), "span": [],
        }
        with tempfile.NamedTemporaryFile(mode="w") as data:
            data.write(sexp(json_data([head_segment, block_segment])))
            data.flush()
            expr = f'(sr.array (lj.decode-json (sd.read "{data.name}")))'
            self.check(f'(= (sc.eval-bitstring-constructor {expr} [[[num "0"] [ev-var "acc"]]] '
                       f'[["acc" binary]]) [ok {value}])', 'true')

    def test_exact_pair_replacement_is_structural(self):
        self.check('(= (sj.replace-exact [ev-tuple [[ev-var "h"] [ev-var "r"]]]'
                   ' [ev-var "s"] [[ev-var "x"] [ev-tuple [[ev-var "h"] [ev-var "r"]]]])'
                   ' [[ev-var "x"] [ev-var "s"]])', 'true')
        self.check('(= (sj.replace-exact [ev-tuple [[ev-var "h"] [ev-var "r"]]]'
                   ' [ev-var "s"] [ev-tuple [[ev-var "r"] [ev-var "h"]]])'
                   ' [ev-tuple [[ev-var "r"] [ev-var "h"]]])', 'true')

    def test_sequence_worker_determinism_requires_a_validated_list_building_closure(self):
        program = fixture()
        source = program["files"][0]
        source["module"] = "Erlang.lists"
        source["contents"] = [definition("seq_loop", 4, returned(atom("ok")))]
        with tempfile.NamedTemporaryFile(mode="w") as data:
            def check_body(body, expected):
                source["contents"][0]["body"] = body
                data.seek(0)
                data.truncate()
                data.write(sexp(json_data(program)))
                data.flush()
                self.check(
                    f'(sj.deterministic-worker? (sr.files (lj.decode-json (sd.read "{data.name}"))) '
                    '"Erlang.lists" "seq_loop" 4)',
                    expected,
                )

            check_body(returned(atom("ok")), "true")
            check_body(remote("-", var(0), integer(1)), "true")
            check_body(remote("-", var(0), integer(1), integer(2)), "false")
            check_body(remote("keys", var(0), module="Erlang.maps"), "false")

    def test_required_call_only_follows_unconditional_uncaught_prefixes(self):
        program = fixture()
        source = program["files"][0]["contents"]
        seed = remote("target", var(0), module="Erlang.subject")
        source.extend([
            definition("target", 1, returned(var(0))),
            definition("outer", 1, {
                "kind": "bind", "vars": [var(1)], "computation": seed,
                "body": returned(atom("true")), "span": [],
            }),
        ])

        def check_body(body, expected, args='[[ev-var "x"]]'):
            source[-1]["body"] = body
            encoded = sexp(json_data(program))
            with tempfile.NamedTemporaryFile(mode="w") as data:
                data.write(encoded)
                data.flush()
                self.check(
                    f'(sj.required-call? (sr.files (lj.decode-json (sd.read "{data.name}"))) '
                    f'"Erlang.subject" "outer" [[ev-var "x"]] '
                    f'"Erlang.subject" "target" {args} 64)',
                    expected,
                )

        binding = source[-1]["body"]
        check_body(binding, "true")
        check_body(binding, "false", '[[ev-var "y"]]')
        check_body({"kind": "andalso", "left": seed,
                    "right": returned(atom("true")), "span": []}, "true")
        check_body({"kind": "andalso", "left": returned(atom("false")),
                    "right": seed, "span": []}, "false")
        check_body({"kind": "bind", "vars": [var(1)],
                    "computation": returned(atom("true")), "body": seed, "span": []}, "false")
        check_body({"kind": "try", "body": seed, "span": []}, "false")
        selected = {"kind": "match", "expressions": [atom("true")], "cases": [
            {"patterns": [atom("true")], "body": seed, "span": []},
            {"patterns": [atom("false")], "body": returned(atom("true")), "span": []},
        ], "span": []}
        check_body(selected, "true")
        selected["cases"][0]["guard"] = returned(atom("false"))
        selected["cases"][1]["patterns"] = [atom("true")]
        check_body(selected, "false")
        del selected["cases"][0]["guard"]
        selected["cases"][1]["patterns"] = [atom("false")]
        selected["expressions"] = [atom("false")]
        check_body(selected, "false")

    def test_required_bind_requires_the_first_result_as_second_argument(self):
        program = fixture()
        source = program["files"][0]["contents"]
        first = remote("first", var(0), module="Erlang.subject")
        second = remote("second", var(1), module="Erlang.subject")
        source.extend([
            definition("first", 1, returned(var(0))),
            definition("second", 1, returned(var(0))),
            definition("outer", 1, {
                "kind": "bind", "vars": [var(1)], "computation": first,
                "body": second, "span": [],
            }),
        ])

        def check_body(body, expected):
            source[-1]["body"] = body
            with tempfile.NamedTemporaryFile(mode="w") as data:
                data.write(sexp(json_data(program)))
                data.flush()
                self.check(
                    f'(sj.required-bind-call? (sr.files (lj.decode-json (sd.read "{data.name}"))) '
                    '"Erlang.subject" "outer" [[ev-var "x"]] '
                    '"Erlang.subject" "first" [[ev-var "x"]] '
                    '"Erlang.subject" "second" [[ev-var "state"]] "state" 64)',
                    expected,
                )

        check_body(source[-1]["body"], "true")
        check_body({"kind": "bind", "vars": [var(1)], "computation": first,
                    "body": remote("second", var(0), module="Erlang.subject"), "span": []}, "false")
        check_body({"kind": "bind", "vars": [var(1)], "computation": first,
                    "body": {"kind": "andalso", "left": returned(atom("false")),
                             "right": second, "span": []}, "span": []}, "false")

    def test_tail_branch_check_rejects_shadowed_preserved_argument(self):
        program = fixture()
        source = program["files"][0]["contents"]
        target = {"kind": "local_call", "name": "target",
                  "args": [var(0), var(1), var(2), var(3)], "span": []}
        source.extend([definition("target", 4, returned(var(0))),
                       definition("outer", 4, target)])

        def check_body(body, expected):
            source[-1]["body"] = body
            with tempfile.NamedTemporaryFile(mode="w") as data:
                data.write(sexp(json_data(program)))
                data.flush()
                self.check(
                    f'(sj.tail-branches-call? (sr.files (lj.decode-json (sd.read "{data.name}"))) '
                    '"Erlang.subject" "outer" [[ev-var "r"] [ev-var "n"] [ev-var "s"] [ev-var "m"]] '
                    '"Erlang.subject" "target" [ev-var "r"] 64)',
                    expected,
                )

        check_body(target, "true")
        check_body({"kind": "bind", "vars": [var(0)], "computation": returned(atom("changed")),
                    "body": target, "span": []}, "false")
        check_body({"kind": "try", "body": target, "span": []}, "false")
        check_body(returned(atom("true")), "false")

    def test_implication_scopes_hypotheses_and_composes(self):
        a = '[returns "Erlang.erlang" "is_integer" [[ev-var "x"]] [ev-atom "true"]]'
        b = '[returns "Erlang.erlang" "is_integer" [[ev-var "y"]] [ev-atom "true"]]'
        self.check(f'(sj.check [] [] [implies {a} {a}] [intro [hypothesis]])', 'true')
        # (A -> B) -> A -> B; both assumptions must be in scope.
        self.check(f'(sj.check [] [] [implies [implies {a} {b}] [implies {a} {b}]] '
                   f'[intro [intro [apply {a} [hypothesis] [hypothesis]]]])', 'true')
        self.check(f'(sj.check [] [] {a} [hypothesis])', 'false')
        self.check(f'(sj.check [] [] [implies {a} {b}] [intro [hypothesis]])', 'false')
        self.check(f'(sj.check [] [] {b} [apply {a} [hypothesis] [hypothesis]])', 'false')

    def test_checked_pure_helpers_exclude_implicit_map_callbacks(self):
        for name, arity in (("filter", 2), ("fold", 3), ("intersect_with", 3), ("merge_with", 3)):
            self.check(
                f'(trap-error (st.pure-call! [] "Erlang.maps" "{name}" {arity} [] false) (/. Error false))',
                'false',
            )
        self.check('(st.pure-call! [] "Erlang.erlang" "band" 2 [] false)', 'true')

    def test_conjunction_projection_does_not_follow_a_builtin_shadow(self):
        program = fixture()
        source = program["files"][0]
        source["module"] = "Erlang.erlang"
        source["contents"] = [definition("is_integer", 1, {
            "kind": "andalso",
            "left": returned(atom("true")),
            "right": remote("is_list", var(0), module="Erlang.erlang"),
            "span": [],
        })]
        with tempfile.NamedTemporaryFile(mode="w") as data:
            data.write(sexp(json_data(program)))
            data.flush()
            files = f'(sr.files (lj.decode-json (sd.read "{data.name}")))'
            self.check(
                f'(= (sr.andalso-path {files} "Erlang.erlang" "is_integer" '
                '[[ev-int "1"]] ["right"]) missing)', 'true',
            )

    def test_return_must_be_evaluated_and_exact(self):
        call = '"Erlang.erlang" "is_integer" [[ev-int 2]]'
        self.check(f'(sj.check [] [[returns {call} [ev-atom "true"]]] [returns {call} [ev-atom "true"]] [evaluate])', 'true')
        self.check(f'(sj.check [] [[returns {call} [ev-atom "false"]]] [returns {call} [ev-atom "false"]] [evaluate])', 'false')
        symbolic = '"Erlang.erlang" "is_integer" [[ev-var "x"]]'
        self.check(f'(sj.check [] [[returns {symbolic} [ev-atom "true"]]] [returns {symbolic} [ev-atom "true"]] [evaluate])', 'false')
        self.check(f'(sj.check [] [[returns {symbolic} [ev-atom "true"]]] [returns {symbolic} [ev-atom "true"]] [axiom])', 'false')

    def test_evaluate_known_uses_exact_equality_under_checked_bounds(self):
        call = '"Erlang.erlang" "-" [[ev-var "x"] [ev-int "1"]]'
        expected = f'[returns {call} [ev-int "1"]]'
        wrong = f'[returns {call} [ev-int "2"]]'
        lower = '[integer-bound "x" "2" at-least]'
        upper = '[integer-bound "x" "3" below]'
        typed = '["x" integer]'
        self.check(f'(sj.check-context [] [] [{typed} {lower} {upper}] [] '
                   f'{expected} [evaluate-known])', 'true')
        self.check(f'(sj.check-context [] [] [{typed} {lower} {upper}] [] '
                   f'{wrong} [evaluate-known])', 'false')
        self.check(f'(sj.check-context [] [] [{typed} {lower}] [] '
                   f'{expected} [evaluate-known])', 'false')
        self.check(f'(sj.check-context [] [] [{lower} {upper}] [] '
                   f'{expected} [evaluate-known])', 'false')

    def test_return_value_comparison_does_not_reorder_maps(self):
        original = '[ev-map [[[ev-int "1"] [ev-atom "a"]] [[ev-int "2"] [ev-atom "b"]]]]'
        reordered = '[ev-map [[[ev-int "2"] [ev-atom "b"]] [[ev-int "1"] [ev-atom "a"]]]]'
        self.check(f'(sj.exact-return? [ok {original}] {original} [])', 'true')
        self.check(f'(sj.exact-return? [ok {original}] {reordered} [])', 'false')

    def test_facts_are_proved_before_use_and_remain_lexically_scoped(self):
        a = '[returns "M" "a" [] [ev-atom "true"]]'
        b = '[returns "M" "b" [] [ev-atom "true"]]'
        goal = f'[implies {a} [implies {b} {a}]]'
        proof = (f'[intro [intro [with-fact {a} [hypothesis] '
                 f'[with-fact {b} [hypothesis] [hypothesis]]]]]')
        self.check(f'(sj.check [] [] {goal} {proof})', 'true')
        self.check(f'(sj.check [] [] {a} [with-fact {a} [hypothesis] [hypothesis]])', 'false')
        self.check(f'(sj.check [] [] [implies {a} {b}] '
                   f'[intro [with-fact {b} [hypothesis] [hypothesis]]])', 'false')
        self.check(f'(sj.check [] [] [implies {a} {a}] '
                   f'[intro [with-fact [implies {a} {a}] [intro [hypothesis]] [hypothesis]]])', 'false')

    def test_symbolic_bitwise_facts_require_independent_evidence(self):
        call = '"Erlang.erlang" "bsr" [[ev-int "8"] [ev-int "1"]]'
        good = f'[returns {call} [ev-int "4"]]'
        false = f'[returns {call} [ev-int "5"]]'
        self.check(f'(sj.check-context [] [validated-calls] [] [] {good} '
                   f'[with-fact {good} [evaluate] [evaluate]])', 'true')
        self.check(f'(sj.check-context [] [validated-calls] [] [] {false} '
                   f'[with-fact {false} [evaluate] [evaluate]])', 'false')
        self.check(f'(sj.check-context [] [validated-calls] [] [] {false} '
                   f'[with-fact {false} [hypothesis] [evaluate]])', 'false')

    def test_existential_witnesses_require_evidence_and_are_scoped(self):
        call = '"Erlang.erlang" "is_integer" [[ev-int "2"]]'
        actual = f'[returns {call} [ev-atom "true"]]'
        existential = f'[exists "v" [returns {call} [ev-var "v"]]]'
        self.check(f'(sj.check [] [{actual}] {existential} [exists-evaluate])', 'true')
        self.check(f'(sj.check [] [] {existential} [exists-evaluate])', 'false')
        self.check(f'(sj.check [] [{actual}] {existential} [exists-intro [ev-atom "true"] [evaluate]])', 'true')
        self.check(f'(sj.check [] [{actual}] {existential} [exists-intro [ev-atom "false"] [evaluate]])', 'false')
        proof = f'[exists-elim {existential} "fresh" [exists-evaluate] [exists-intro [ev-var "fresh"] [hypothesis]]]'
        self.check(f'(sj.check [] [{actual}] {existential} {proof})', 'true')
        forged = f'[returns {call} [ev-var "fresh"]]'
        self.check(f'(sj.check [] [{actual}] {forged} [exists-elim {existential} "fresh" [exists-evaluate] [hypothesis]])', 'false')
        self.check(f'(sj.check [] [{actual}] {existential} [exists-elim {existential} "fresh" [hypothesis] [exists-intro [ev-var "fresh"] [hypothesis]]])', 'false')

    def test_integer_return_witness_uses_kernel_refinements(self):
        call = '"Erlang.erlang" "+" [[ev-var "x"] [ev-int "1"]]'
        allowed = f'[returns {call} [ev-atom "true"]]'
        existential = f'[exists "value" [returns {call} [ev-var "value"]]]'
        proof = f'[exists-elim {existential} "fresh" [exists-evaluate] [exists-intro [ev-var "fresh"] [hypothesis]]]'
        self.check(f'(sj.check-context [] [{allowed}] [["x" integer]] [] {existential} {proof})', 'true')
        self.check(f'(sj.check-context [] [{allowed}] [] [] {existential} {proof})', 'false')
        self.check(f'(sj.check-context [] [{allowed}] [["fresh" integer] ["x" integer]] [] {existential} {proof})', 'false')

    def test_evaluation_cannot_bind_its_own_input_as_the_result(self):
        call = '"Erlang.erlang" "+" [[ev-var "x"] [ev-int "1"]]'
        allowed = f'[returns {call} [ev-atom "true"]]'
        fixed_point = f'[exists "x" [returns {call} [ev-var "x"]]]'
        self.check(f'(sj.check-context [] [{allowed}] [["x" integer]] [] '
                   f'{fixed_point} [exists-evaluate])', 'false')

    def test_integer_existentials_check_type_and_scope(self):
        call = '"Erlang.erlang" "+" [[ev-var "x"] [ev-int "1"]]'
        allowed = f'[returns {call} [ev-atom "true"]]'
        integer = f'[exists-integer "v" [returns {call} [ev-var "v"]]]'
        proof = f'[exists-integer-elim {integer} "fresh" [exists-integer-evaluate] [exists-integer-intro [ev-var "fresh"] [hypothesis]]]'
        self.check(f'(sj.check-context [] [{allowed}] [["x" integer]] [] {integer} {proof})', 'true')
        self.check(f'(sj.check-context [] [{allowed}] [] [] {integer} {proof})', 'false')
        self.check(f'(sj.check-context [] [{allowed}] [["x" integer] ["fresh" bound]] [] {integer} {proof})', 'false')
        bool_call = '"Erlang.erlang" "is_integer" [[ev-int "1"]]'
        bool_allowed = f'[returns {bool_call} [ev-atom "true"]]'
        false_integer = f'[exists-integer "v" [returns {bool_call} [ev-var "v"]]]'
        self.check(f'(sj.check [] [{bool_allowed}] {false_integer} [exists-integer-evaluate])', 'false')
        self.check(f'(sj.check [] [{bool_allowed}] {false_integer} [exists-integer-intro [ev-atom "true"] [evaluate]])', 'false')
        self.check(f'(sj.check [] [{bool_allowed}] {false_integer} [exists-integer-intro [ev-add [ev-atom "true"] [ev-int "1"]] [hypothesis]])', 'false')
        escaped = f'[returns {call} [ev-var "fresh"]]'
        self.check(f'(sj.check-context [] [{allowed}] [["x" integer]] [] {escaped} '
                   f'[exists-integer-elim {integer} "fresh" [exists-integer-evaluate] [hypothesis]])', 'false')

    def test_nonnegative_integer_existentials_check_witness_and_scope(self):
        self.check('(sj.nonnegative-integer-witness? [ev-add [ev-mul [ev-int "2"] [ev-var "w"]] [ev-int "1"]] [[integer-bound "w" "0" at-least] ["w" integer]])', 'true')
        body = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        claim = f'[exists-nonnegative-integer "n" {body}]'
        allowed = '[returns "Erlang.erlang" "is_integer" [[ev-int "1"]] [ev-atom "true"]]'
        self.check(f'(sj.check [] [{allowed}] {claim} '
                   '[exists-nonnegative-integer-intro [ev-int "1"] [evaluate]])', 'true')
        self.check(f'(sj.check [] [{allowed}] {claim} '
                   '[exists-nonnegative-integer-intro [ev-int "-1"] [evaluate]])', 'false')
        opened = (f'[exists-nonnegative-integer-elim {claim} "fresh" [hypothesis] '
                  '[exists-nonnegative-integer-intro [ev-var "fresh"] [hypothesis]]]')
        self.check(f'(sj.check-context [] [] [] [{claim}] {claim} {opened})', 'true')
        self.check(f'(sj.check-context [] [] [["fresh" integer]] [{claim}] {claim} {opened})', 'false')
        escaped = '[returns "Erlang.erlang" "is_integer" [[ev-var "fresh"]] [ev-atom "true"]]'
        self.check(f'(sj.check-context [] [] [] [{claim}] {escaped} {opened})', 'false')

    def test_integer_plus_nonnegative_is_at_least_base(self):
        comparison = '(sn.numeric ">=" [[ev-add [ev-var "n"] [ev-var "r"]] [ev-var "n"]] {context})'
        positive = '[["n" integer] ["r" integer] [integer-bound "r" "0" at-least]]'
        negative = '[["n" integer] ["r" integer] [integer-bound "r" "0" below]]'
        untyped = '[["n" integer] [integer-bound "r" "0" at-least]]'
        untyped_base = '[["r" integer] [integer-bound "r" "0" at-least]]'
        for context, expected in [(positive, 'true'), (negative, 'false'),
                                  (untyped, 'false'), (untyped_base, 'false')]:
            self.check(f'(= {comparison.format(context=context)} [ok [ev-atom "true"]])', expected)

    def test_normalized_integer_return_checks_coefficients_and_types(self):
        actual = '[ev-add [ev-add [ev-var "p"] [ev-var "w"]] [ev-int "1"]]'
        same = '[ev-add [ev-var "p"] [ev-add [ev-var "w"] [ev-int "1"]]]'
        different = '[ev-add [ev-var "p"] [ev-add [ev-var "w"] [ev-int "2"]]]'
        typed = '[["p" integer] ["w" integer]]'
        self.check(f'(sj.normalized-integer-return? [ok {actual}] {same} {typed})', 'true')
        self.check(f'(sj.normalized-integer-return? [ok {actual}] {different} {typed})', 'false')
        self.check(f'(sj.normalized-integer-return? [ok {actual}] {same} [])', 'false')
        self.check(f'(sj.normalized-integer-return? [blocked "x"] {same} {typed})', 'false')

    def test_integer_order_cancellation_checks_types_and_offset(self):
        comparison = ('(sn.numeric ">=" [[ev-add [ev-var "x"] [ev-add [ev-var "z"] [ev-int "-1"]]] '
                      '[ev-add [ev-var "x"] [ev-int "-1"]]] {context})')
        positive = '[["x" integer] ["z" integer] [integer-bound "z" "0" at-least]]'
        negative = '[["x" integer] ["z" integer] [integer-bound "z" "0" below]]'
        untyped = '[["z" integer] [integer-bound "z" "0" at-least]]'
        self.check(f'(= {comparison.format(context=positive)} [ok [ev-atom "true"]])', 'true')
        self.check(f'(= {comparison.format(context=negative)} [ok [ev-atom "false"]])', 'true')
        self.check(f'(= {comparison.format(context=untyped)} [ok [ev-atom "true"]])', 'false')

    def test_integer_witness_literal_must_be_canonical(self):
        claim = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        goal = f'[exists-integer "n" [implies {claim} {claim}]]'
        for value, expected in (('[ev-int "2"]', 'true'), ('[ev-int "02"]', 'false'),
                                ('[ev-int "bad"]', 'false'), ('[ev-int 2]', 'false')):
            self.check(f'(sj.check [] [] {goal} [exists-integer-intro {value} [intro [hypothesis]]])',
                       expected)

    def test_quantified_auxiliary_must_be_proved_and_closed(self):
        atom = '[returns "Erlang.erlang" "is_integer" [[ev-var "x"]] [ev-atom "true"]]'
        inv = f'[forall "x" [implies {atom} {atom}]]'
        goal_atom = '[returns "Erlang.erlang" "is_integer" [[ev-var "z"]] [ev-atom "true"]]'
        goal = f'[implies {goal_atom} {goal_atom}]'
        auxiliary = '[induct-list "h" "t" [vacuous] [vacuous] [intro [hypothesis]]]'
        use = f'[forall-elim {inv} [ev-var "z"] [hypothesis]]'
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} [with-aux {inv} {auxiliary} {use}])', 'true')
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} [with-aux {inv} [hypothesis] {use}])', 'false')
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} [with-aux {inv} [induct-list "h" "h" [vacuous] [vacuous] [intro [hypothesis]]] {use}])', 'false')
        invalid = '[forall "x" [returns "Erlang.erlang" "is_integer" [[ev-var "free"]] [ev-atom "true"]]]'
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} [with-aux {invalid} [hypothesis] {use}])', 'false')
        invalid = '[forall "x" [returns "Untrusted" "bogus" [[ev-var "x"]] [ev-atom "true"]]]'
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} [with-aux {invalid} [hypothesis] {use}])', 'false')

    def test_scoped_auxiliary_is_checked_in_the_current_context(self):
        premise = '[returns "Erlang.erlang" "is_integer" [[ev-var "z"]] [ev-atom "true"]]'
        auxiliary = f'[forall "x" [implies {premise} {premise}]]'
        intro = '[forall-intro "fresh" [intro [hypothesis]]]'
        use = f'[forall-elim {auxiliary} [ev-nil] [hypothesis]]'
        goal = f'[implies {premise} {premise}]'
        proof = f'[with-scoped-aux {auxiliary} {intro} {use}]'
        self.check(f'(sj.check-context [] [] [["z" bound]] [[apply-dispatch]] {goal} {proof})', 'true')
        self.check(f'(sj.check-context [] [] [] [[apply-dispatch]] {goal} {proof})', 'false')
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} '
                   f'[with-scoped-aux {auxiliary} [hypothesis] {use}])', 'false')
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} {use})', 'false')
        forged = auxiliary.replace('"is_integer"', '"unknown"')
        self.check(f'(sj.check-context [] [] [["z" bound]] [] {goal} '
                   f'[with-scoped-aux {forged} {intro} {use}])', 'false')

    def test_forall_substitution_cannot_capture_nested_witness(self):
        body = '[exists "captured" [returns "Erlang.erlang" "is_integer" [[ev-var "x"]] [ev-atom "true"]]]'
        quantified = f'[forall "x" {body}]'
        goal = '[exists "captured" [returns "Erlang.erlang" "is_integer" [[ev-var "captured"]] [ev-atom "true"]]]'
        self.check(f'(sj.check-context [] [] [["captured" bound]] [{quantified}] {goal} '
                   f'[forall-elim {quantified} [ev-var "captured"] [hypothesis]])', 'false')
        self.check(f'(sj.check-context [] [] [["captured" bound]] [] {quantified} '
                   f'[forall-intro "captured" [hypothesis]])', 'false')

    def test_pair_split_preserves_shadowed_induction_motives(self):
        body = '[returns "Erlang.erlang" "is_integer" [[ev-var "h"]] [ev-atom "true"]]'
        pair = '[ev-tuple [[ev-var "left"] [ev-var "right"]]]'
        for tag, rule, offset, bound, direction in (
            ('induction-hypothesis', 'use-induction-hypothesis', '-1', '1', 'at-least'),
            ('negative-induction-hypothesis', 'use-induction-hypothesis', '1', '0', 'below'),
            ('strong-induction-hypothesis', 'use-strong-induction-hypothesis', '-2', '2', 'at-least'),
        ):
            ih = f'[{tag} "k" "h" {body}]'
            self.check(f'(= (sj.substitute "h" {pair} {ih}) {ih})', 'true')
            self.check(f'(sj.capture-free? "free" [ev-var "h"] {ih})', 'false')
            self.check(f'(sj.capture-free? "h" [ev-var "h"] {ih})', 'true')
            free_body = body.replace('"h"', '"free"')
            free_ih = f'[{tag} "k" "h" {free_body}]'
            replaced = f'[{tag} "k" "h" {free_body.replace("[ev-var " + chr(34) + "free" + chr(34) + "]", pair)}]'
            self.check(f'(= (sj.substitute "free" {pair} {free_ih}) {replaced})', 'true')
            value = f'[ev-add [ev-var "k"] [ev-int "{offset}"]]'
            goal = body.replace('[ev-var "h"]', value)
            refs = f'[["h" bound] [integer-bound "k" "{bound}" {direction}] ["k" integer]]'
            proof = (f'[cases-pair "h" "left" "right" '
                     f'[{rule} {value}] [{rule} {value}]]')
            self.check(f'(sj.check-context [] [] {refs} [{ih}] {goal} {proof})', 'true')
        self.check('(sj.check-context [] [] [["h" nonlist]] [] '
                   '[implies [returns "Erlang.erlang" "is_integer" [[ev-int "0"]] [ev-atom "true"]] '
                   '[returns "Erlang.erlang" "is_integer" [[ev-int "0"]] [ev-atom "true"]]] '
                   '[cases-pair "h" "l" "r" [intro [hypothesis]] [intro [hypothesis]]])', 'false')

    def test_fresh_reverse_return_equality_is_scoped_and_checked(self):
        v = lambda x: f'[ev-var "{x}"]'
        nil = '[ev-nil]'
        reverse = lambda arg, out: f'[returns "Erlang.lists" "reverse" [{arg} {nil}] {out}]'
        identity = lambda x: f'[returns "Erlang.erlang" "++" [{nil} {x}] {x}]'
        body = f'[and {reverse(nil, v("r"))} {identity(v("r"))}]'
        witness = f'[exists "r" {body}]'
        exists_proof = f'[exists-intro {nil} [and-intro [evaluate-known] [evaluate-known]]]'
        prop = identity(v("fresh"))
        witness_return = reverse(nil, v("fresh"))
        checked = (f'[exists-reverse-equal {witness} "fresh" {nil} [{nil} {nil}] {prop} '
                   f'{exists_proof} [evaluate-known] '
                   f'[and-left {prop} [hypothesis]] [and-right {witness_return} [hypothesis]]]')
        goal = identity(nil)
        self.check(f'(sj.check [] [validated-calls] {goal} {checked})', 'true')
        self.check(f'(sj.check [] [validated-calls] {goal} '
                   f'{checked.replace("[evaluate-known] [and-left", "[hypothesis] [and-left")})', 'false')
        self.check(f'(sj.check [] [validated-calls] {goal} '
                   f'{checked.replace("[and-left " + prop, "[and-right " + prop)})', 'false')
        self.check(f'(sj.check [] [validated-calls] {goal} '
                   f'{checked.replace(f"[{nil} {nil}] {prop}", f"[[ev-atom {chr(34)}wrong{chr(34)}] {nil}] {prop}")})', 'false')
        self.check(f'(sj.check-context [] [validated-calls] [["fresh" bound]] [] {goal} {checked})', 'false')
        self.check(f'(sj.check [] [validated-calls] {goal} '
                   f'{checked.replace("Erlang.lists", "Erlang.erlang")})', 'false')
        capture_prop = f'[forall "x" {identity(v("fresh"))}]'
        capture_goal = f'[forall "x" {identity(v("x"))}]'
        known = reverse(nil, v("x"))
        capture = (f'[exists-reverse-equal {witness} "fresh" {v("x")} [{nil} {nil}] '
                   f'{capture_prop} {exists_proof} [hypothesis] '
                   f'[and-left {prop} [hypothesis]] [and-right {witness_return} [hypothesis]]]')
        self.check(f'(sj.check-context [] [validated-calls] [["x" bound]] [{known}] '
                   f'{capture_goal} {capture})', 'false')
    def test_scoped_integer_expression_relation_checks_both_branches(self):
        first, step, last = '[ev-var "first"]', '[ev-var "step"]', '[ev-var "last"]'
        boundary = f'[ev-add {first} [ev-neg {step}]]'
        truth = '[ev-var "truth"]'
        less = f'[returns "Erlang.erlang" "<" [{boundary} {last}] {truth}]'
        greater = f'[returns "Erlang.erlang" ">" [{last} {boundary}] {truth}]'
        goal = f'[exists "truth" [and {less} {greater}]]'
        proof = (f'[cases-integer-expression-relation {boundary} {last} '
                 '[exists-intro [ev-atom "true"] [and-intro [normalize-return [evaluate-known]] [normalize-return [evaluate-known]]]] '
                 '[exists-intro [ev-atom "false"] [and-intro [normalize-return [evaluate-known]] [normalize-return [evaluate-known]]]]]')
        refs = '[["first" integer] ["step" integer] ["last" integer]]'
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {proof})', 'true')
        self.check(f'(sj.check-context [] [validated-calls] [["first" integer] ["last" integer]] [] {goal} {proof})', 'false')
        wrong = proof.replace(f'{boundary} {last}', f'[ev-add {first} {step}] {last}', 1)
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} {wrong})', 'false')
        self.check(f'(sj.check-context [] [validated-calls] {refs} [] {goal} '
                   f'[cases-integer-expression-relation {first} {first} [hypothesis] [hypothesis]])', 'false')

    def test_typed_stride_normalization_preserves_exact_integer_content(self):
        context = '[["k" integer] ["step" integer] ["x" integer]]'
        x, k, step = '[ev-var "x"]', '[ev-var "k"]', '[ev-var "step"]'
        neg = f'[ev-neg {step}]'
        x4 = x
        for _ in range(4):
            x4 = f'[ev-add {x4} {neg}]'
        expected = f'[ev-add {x} [ev-neg [ev-mul {k} {step}]]]'
        previous = f'[ev-add {x4} [ev-neg [ev-mul [ev-add {k} [ev-int "-4"]] {step}]]]'
        expr = lambda value: f'(sj.normalize-value {value} {context})'
        self.check(f'(= {expr(expected)} {expr(previous)})', 'true')
        wrong = previous.replace('[ev-int "-4"]', '[ev-int "-3"]')
        self.check(f'(= {expr(expected)} {expr(wrong)})', 'false')
        self.check(f'(sj.normalize-value [ev-mul [ev-int "3"] {step}] [["step" bound]])',
                   'invalid-integer-expression')
        self.check('(sj.normalize-value [ev-neg [ev-add [ev-int "1"] [ev-atom "bad"]]] [])',
                   'invalid-integer-expression')

    def test_scoped_intrinsic_witness_equality(self):
        var = lambda name: f'[ev-var "{name}"]'
        nil = '[ev-nil]'
        identity = lambda value: f'[returns "Erlang.erlang" "++" [{nil} {value}] {value}]'
        for module, call in (("Erlang.lists", "reverse"), ("Erlang.erlang", "++")):
            returned = lambda result: f'[returns "{module}" "{call}" [{nil} {nil}] {result}]'
            body = f'[and {returned(var("w"))} {identity(var("w"))}]'
            witness = f'[exists "w" {body}]'
            exists = f'[exists-intro {nil} [and-intro [evaluate-known] [evaluate-known]]]'
            prop = identity(var("fresh"))
            rule = (f'[exists-intrinsic-equal "{module}" "{call}" {witness} "fresh" {nil} '
                    f'[{nil} {nil}] {prop} {exists} [evaluate-known] '
                    f'[and-left {prop} [hypothesis]] [and-right {returned(var("fresh"))} [hypothesis]]]')
            goal = identity(nil)
            self.check(f'(sj.check [] [validated-calls] {goal} {rule})', 'true')
            wrong_args = rule.replace(f'[{nil} {nil}] {prop}', f'[[ev-atom "wrong"] {nil}] {prop}')
            self.check(f'(sj.check [] [validated-calls] {goal} {wrong_args})', 'false')
            wrong_call = rule.replace(f'"{module}" "{call}" {witness}', f'"Erlang.lists" "nth" {witness}')
            self.check(f'(sj.check [] [validated-calls] {goal} {wrong_call})', 'false')
            self.check(f'(sj.check-context [] [validated-calls] [["fresh" bound]] [] {goal} {rule})', 'false')
            capture_prop = f'[forall "x" {identity(var("fresh"))}]'
            capture_goal = f'[forall "x" {identity(var("x"))}]'
            known = returned(var("x"))
            capture = (f'[exists-intrinsic-equal "{module}" "{call}" {witness} "fresh" {var("x")} '
                       f'[{nil} {nil}] {capture_prop} {exists} [hypothesis] '
                       f'[and-left {prop} [hypothesis]] [and-right {returned(var("fresh"))} [hypothesis]]]')
            self.check(f'(sj.check-context [] [validated-calls] [["x" bound]] [{known}] {capture_goal} {capture})', 'false')

    def test_untyped_witness_is_a_valid_term_in_scope(self):
        claim = '[returns "Erlang.erlang" "is_integer" [[ev-var "n"]] [ev-atom "true"]]'
        goal = f'[exists "n" [implies {claim} {claim}]]'
        for value, expected in (('[ev-nil]', 'true'), ('[ev-var "unknown"]', 'false'),
                                ('[ev-int "malformed"]', 'false'), ('[ev-exception "error"]', 'false')):
            self.check(f'(sj.check [] [] {goal} [exists-intro {value} [intro [hypothesis]]])',
                       expected)

    def test_specialization_arithmetic_requires_integer_operands(self):
        value = '[ev-add [ev-var "x"] [ev-int "1"]]'
        self.check(f'(sj.valid-value-in-scope? {value} [["x" integer]])', 'true')
        self.check(f'(sj.valid-value-in-scope? {value} [["x" bound]])', 'false')
        self.check('(sj.valid-value-in-scope? [ev-add [ev-atom "true"] [ev-int "1"]] [])', 'false')
        claim = '[returns "Erlang.erlang" "is_integer" [[ev-int "0"]] [ev-atom "true"]]'
        self.check(f'(sj.check [] [] {claim} [evaluate-known])', 'true')
        forged = '[returns "Erlang.erlang" "is_integer" [[ev-var "x"]] [ev-atom "true"]]'
        self.check(f'(sj.check [] [] {forged} [evaluate-known])', 'false')

    def test_conjunction_and_integer_quantification_require_evidence(self):
        a = '[returns "Erlang.erlang" "is_integer" [[ev-int "0"]] [ev-atom "true"]]'
        b = '[returns "Erlang.erlang" "is_integer" [[ev-int "1"]] [ev-atom "true"]]'
        pair = f'[and {a} {b}]'
        self.check(f'(sj.check [] [{a} {b}] {pair} [and-intro [evaluate] [evaluate]])', 'true')
        self.check(f'(sj.check [] [{a} {b}] {a} [and-left {b} [and-intro [evaluate] [evaluate]]])', 'true')
        self.check(f'(sj.check [] [{a}] {pair} [and-intro [evaluate] [evaluate]])', 'false')
        term = '[ev-add [ev-var "i"] [ev-int "1"]]'
        body = f'[returns "Erlang.erlang" "is_integer" [{term}] [ev-atom "true"]]'
        quantified = f'[forall-integer "i" {body}]'
        invariant = f'[forall "unused" {quantified}]'
        self.check(f'(sj.valid-proposition? [] {invariant} [])', 'true')
        self.check(f'(sj.valid-proposition? [] [forall "unused" [forall "i" {body}]] [])', 'false')
        proof = f'[forall-intro "x" [forall-integer-intro "j" [evaluate-known]]]'
        self.check(f'(sj.check [] [] {invariant} {proof})', 'true')
        goal = '[returns "Erlang.erlang" "is_integer" [[ev-add [ev-var "n"] [ev-int "1"]]] [ev-atom "true"]]'
        self.check(f'(sj.check-context [] [] [["n" integer]] [{quantified}] {goal} [forall-integer-elim {quantified} [ev-var "n"] [hypothesis]])', 'true')
        self.check(f'(sj.check-context [] [] [["n" bound]] [{quantified}] {goal} [forall-integer-elim {quantified} [ev-var "n"] [hypothesis]])', 'false')

    def test_batched_universal_elimination_checks_every_domain_and_exact_conclusion(self):
        argument = '[ev-add [ev-var "n"] [ev-int "1"]]'
        body = '[returns "Erlang.erlang" "is_integer" [[ev-add [ev-var "i"] [ev-int "1"]]] [ev-atom "true"]]'
        quantified = f'[forall "unused" [forall-integer "i" {body}]]'
        goal = f'[returns "Erlang.erlang" "is_integer" [{argument}] [ev-atom "true"]]'
        for refinement, conclusion, witnesses, expected in (
            ('integer', goal, '[[ev-nil] [ev-var "n"]]', 'true'),
            ('bound', goal, '[[ev-nil] [ev-var "n"]]', 'false'),
            ('integer', goal.replace('"true"', '"false"'), '[[ev-nil] [ev-var "n"]]', 'false'),
            ('integer', goal, '[[ev-nil]]', 'false'),
            ('integer', goal, '[[ev-nil] [ev-var "n"] [ev-nil]]', 'false'),
        ):
            with self.subTest(refinement=refinement, conclusion=conclusion, witnesses=witnesses):
                self.check(
                    f'(sj.check-context [] [] [["n" {refinement}]] [{quantified}] {conclusion} '
                    f'[forall-elim-many {quantified} {witnesses} [hypothesis]])',
                    expected,
                )

    def test_batched_specialization_normalizes_only_a_final_atomic_return(self):
        add = '[ev-add [ev-var "i"] [ev-int "1"]]'
        body = f'[returns "Erlang.erlang" "is_integer" [{add}] [ev-atom "true"]]'
        quantified = f'[forall-integer "i" [forall "unused" {body}]]'
        normalized = body.replace(add, '[ev-int "3"]')
        partial = body.replace('[ev-var "i"]', '[ev-int "2"]')
        for goal, witnesses, expected in (
            (f'[forall "unused" {partial}]', '[[ev-int "2"]]', 'true'),
            (f'[forall "unused" {normalized}]', '[[ev-int "2"]]', 'false'),
            (normalized, '[[ev-int "2"] [ev-nil]]', 'true'),
            (normalized.replace('"is_integer"', '"is_float"'), '[[ev-int "2"] [ev-nil]]', 'false'),
        ):
            with self.subTest(goal=goal, witnesses=witnesses):
                self.check(
                    f'(sj.check-context [] [] [] [{quantified}] {goal} '
                    f'[forall-elim-many {quantified} {witnesses} [hypothesis]])',
                    expected,
                )

    def test_append_uses_only_checked_matching_recursive_facts(self):
        tail = '[returns "Erlang.erlang" "++" [[ev-var "tail"] [ev-var "right"]] [ev-var "joined"]]'
        whole = '[returns "Erlang.erlang" "++" [[ev-cons [ev-var "head"] [ev-var "tail"]] [ev-var "right"]] [ev-cons [ev-var "head"] [ev-var "joined"]]]'
        refs = '[["head" bound] ["tail" bound] ["right" bound] ["joined" bound]]'
        proof = f'[intro [with-fact {tail} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context [] [] {refs} [] [implies {tail} {whole}] {proof})', 'true')
        self.check(f'(sj.check-context [] [] {refs} [] {whole} [with-fact {tail} [hypothesis] [evaluate-known]])', 'false')
        wrong = tail.replace('[ev-var "right"]', '[ev-var "head"]')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {wrong} {whole}] [intro [with-fact {wrong} [hypothesis] [evaluate-known]]])', 'false')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {whole} {whole}] [intro [with-fact {whole} [hypothesis] [evaluate-known]]])', 'false')

    def test_reverse_uses_only_checked_exact_recursive_facts(self):
        tail = '[returns "Erlang.lists" "reverse" [[ev-var "tail"] [ev-cons [ev-var "head"] [ev-var "acc"]]] [ev-var "result"]]'
        whole = '[returns "Erlang.lists" "reverse" [[ev-cons [ev-var "head"] [ev-var "tail"]] [ev-var "acc"]] [ev-var "result"]]'
        refs = '[["head" bound] ["tail" bound] ["acc" bound] ["result" bound]]'
        proof = f'[intro [with-fact {tail} [hypothesis] [evaluate-known]]]'
        self.check(f'(sj.check-context [] [] {refs} [] [implies {tail} {whole}] {proof})', 'true')
        self.check(f'(sj.check-context [] [] {refs} [] {whole} [with-fact {tail} [hypothesis] [evaluate-known]])', 'false')
        wrong_acc = tail.replace('[ev-var "acc"]', '[ev-var "tail"]')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {wrong_acc} {whole}] [intro [with-fact {wrong_acc} [hypothesis] [evaluate-known]]])', 'false')
        wrong_module = tail.replace('"Erlang.lists"', '"Erlang.erlang"')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {wrong_module} {whole}] [intro [with-fact {wrong_module} [hypothesis] [evaluate-known]]])', 'false')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {whole} {whole}] [intro [with-fact {whole} [hypothesis] [evaluate-known]]])', 'false')

    def test_reverse_recursive_fact_preserves_closure_identity(self):
        closure = '[ev-function jfalse "M" "f" "0" [[ev-int "1"]]]'
        tail_args = f'[[ev-var "tail"] [ev-cons {closure} [ev-cons [ev-atom "a"] [ev-var "acc"]]]]'
        whole_args = f'[[ev-cons [ev-atom "a"] [ev-cons {closure} [ev-var "tail"]]] [ev-var "acc"]]'
        tail = f'[returns "Erlang.lists" "reverse" {tail_args} [ev-var "result"]]'
        whole = f'[returns "Erlang.lists" "reverse" {whole_args} [ev-var "result"]]'
        refs = '[["tail" bound] ["acc" bound] ["result" bound]]'
        self.check(f'(sj.check-context [] [] {refs} [] [implies {tail} {whole}] [intro [with-fact {tail} [hypothesis] [evaluate-known]]])', 'true')
        self.check(f'(sj.check-context [] [] {refs} [] [implies {tail} {whole}] [intro [evaluate-known]])', 'false')
        for wrong in [tail.replace('[ev-int "1"]', '[ev-int "2"]'),
                      tail.replace('jfalse', 'jtrue')]:
            self.check(f'(sj.check-context [] [] {refs} [] [implies {wrong} {whole}] [intro [with-fact {wrong} [hypothesis] [evaluate-known]]])', 'false')

    def test_return_normalization_requires_integer_evidence(self):
        claim = '[returns "Erlang.erlang" "is_integer" [[ev-add [ev-int "0"] [ev-var "x"]]] [ev-atom "true"]]'
        hypothesis = '[returns "Erlang.erlang" "is_integer" [[ev-var "x"]] [ev-atom "true"]]'
        self.check(f'(sj.check-context [] [] [["x" integer]] [{hypothesis}] {claim} [normalize-return [hypothesis]])', 'true')
        self.check(f'(sj.check-context [] [] [["x" bound]] [{hypothesis}] {claim} [normalize-return [hypothesis]])', 'false')
