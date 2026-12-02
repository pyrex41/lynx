"""Focused checks for the Core control evaluator extension."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_kernel import HOST, ROOT, SHEN, MODULES, atom, fixture, integer, json_data, node, remote, returned, sexp, var


@unittest.skipUnless(HOST.is_file(), "set LYNX_SHEN_HOST to the Shen/JIT executable")
class ControlTests(unittest.TestCase):
    def evaluate(self, body, fuel=100, env="[]", check_env=None, rejected=False):
        request = fixture(body=body)
        with tempfile.TemporaryDirectory(prefix="lynx-shen-control-") as tmp:
            data = Path(tmp) / "request.sexp"
            data.write_text(sexp(json_data(request)) + "\n")
            check_env = env if check_env is None else check_env
            validate = ('(trap-error (sc.comp! (sr.get Def "body") ' + check_env + ' (sr.files Request) (sr.get File "module")) '
                        '(/. Error "REJECTED"))' if rejected else
                        '(sc.comp! (sr.get Def "body") ' + check_env + ' (sr.files Request) (sr.get File "module"))')
            outcome = '(pr Valid)' if rejected else (
                '(pr (sc.eval (sr.get Def "body") ' + env + ' (sr.files Request) (sr.get File "module") [] '
                + str(fuel) + '))')
            expr = ('(do (set *hush* false) (let Request (lj.decode-json '
                    '(hd (read-from-string-unprocessed (read-file-as-string "' + str(data) + '")))) '
                    'File (hd (sr.files Request)) Def (hd (sr.array (sr.get File "contents"))) '
                    'Valid ' + validate + ' ' + outcome + '))')
            command = [str(HOST), "eval", "-q"]
            for module in MODULES:
                command.extend(["-l", str(SHEN / "shen" / module)])
            command.extend(["-e", expr])
            result = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=20)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return result.stdout.strip()

    def test_try_catches_raised_exception(self):
        caught = {"kind": "try", "vars": [var(1)], "computation":
                  {"kind": "raise", "class": "throw", "reason": {"kind": "atom", "value": "x", "span": []}, "span": []},
                  "body": returned(var(1)), "exception_vars": [var(2), var(3)],
                  "handler": returned({"kind": "atom", "value": "caught", "span": []}), "span": []}
        self.assertIn("ev-atom caught", self.evaluate(caught))

    def test_try_does_not_catch_fuel_exhaustion(self):
        raised = {"kind": "try", "vars": [var(1)], "computation": returned({"kind": "atom", "value": "ok", "span": []}),
                  "body": returned(var(1)), "exception_vars": [var(2), var(3)],
                  "handler": returned({"kind": "atom", "value": "caught", "span": []}), "span": []}
        self.assertIn("blocked fuel-exhausted", self.evaluate(raised, fuel=1))

    def test_symbolic_short_circuit_operand_blocks_without_catching(self):
        operand = {"kind": "andalso", "left": returned(var()),
                   "right": returned({"kind": "atom", "value": "true", "span": []}), "span": []}
        body = {"kind": "try", "vars": [var(1)], "computation": operand,
                "body": returned(var(1)), "exception_vars": [var(2), var(3)],
                "handler": returned({"kind": "atom", "value": "caught", "span": []}), "span": []}
        env = '[[[num "0"] [ev-var "unknown"]]]'
        result = self.evaluate(body, env='[[[num "0"] [ev-var "unknown"]]]',
                               check_env='[[num "0"]]')
        self.assertIn("blocked andalso left operand undecided", result)
        self.assertNotIn("caught", result)

    def test_false_or_raising_clause_guards_fall_through(self):
        yes = {"kind": "atom", "value": "yes", "span": []}
        no = {"kind": "atom", "value": "no", "span": []}
        for guard in (returned({"kind": "atom", "value": "false", "span": []}),
                      {"kind": "raise", "class": "error", "reason": no, "span": []}):
            body = {"kind": "match", "expressions": [{"kind": "atom", "value": "input", "span": []}], "span": [],
                    "cases": [{"patterns": [var(1)], "guard": guard, "body": returned(yes), "span": []},
                              {"patterns": [var(2)], "body": returned(no), "span": []}]}
            self.assertIn("ev-atom no", self.evaluate(body))

    def test_unmatched_case_uses_lean_fallback_reason(self):
        for values, patterns, expected in (
            ([atom("input")], [atom("other")], "ev-atom input"),
            ([atom("input"), integer(3)], [atom("other"), var(1)],
             "ev-tuple [[ev-atom input] [ev-int 3]]"),
        ):
            body = {"kind": "match", "expressions": values, "span": [], "cases": [
                {"patterns": patterns, "body": returned(atom("true")), "span": []},
            ]}
            self.assertEqual(self.evaluate(body),
                             f"[error error [ev-tuple [[ev-atom case_clause] [{expected}]]]]")

    def test_unknown_guard_blocks_instead_of_falling_through(self):
        body = {"kind": "match", "expressions": [var(0)], "span": [],
                "cases": [{"patterns": [var(1)],
                           "guard": {"kind": "remote_call", "module": "Erlang.erlang", "name": "is_integer",
                                     "purity": "pure", "args": [var(1)], "span": []},
                           "body": returned({"kind": "atom", "value": "yes", "span": []}), "span": []},
                          {"patterns": [var(2)],
                           "body": returned({"kind": "atom", "value": "no", "span": []}), "span": []}]}
        result = self.evaluate(body, env='[[[num "0"] [ev-var "unknown"]]]',
                               check_env='[[num "0"]]')
        self.assertIn("blocked symbolic predicate is undecided", result)
        self.assertNotIn("ev-atom no", result)

        body["cases"][0]["guard"] = returned(var(1))
        result = self.evaluate(body, env='[[[num "0"] [ev-var "unknown"]]]',
                               check_env='[[num "0"]]')
        self.assertIn("blocked guard result is undecided", result)
        self.assertNotIn("ev-atom no", result)

    def test_true_guard_body_keeps_pattern_bindings(self):
        body = {"kind": "match", "expressions": [{"kind": "atom", "value": "matched", "span": []}], "span": [],
                "cases": [{"patterns": [var(1)], "guard": returned({"kind": "atom", "value": "true", "span": []}),
                           "body": returned(var(1)), "span": []}]}
        self.assertIn("ev-atom matched", self.evaluate(body))

    def test_raw_exception_token_alias_pattern_is_rejected_for_nested_return(self):
        alias = {"kind": "alias", "var": var("OuterToken"), "pattern": var("InnerToken"), "span": []}
        nested = {"kind": "tuple", "elements": [var("OuterToken")], "span": []}
        handler = {"kind": "match", "expressions": [var(2), var(3), var(4)], "span": [],
                   "cases": [{"patterns": [atom("error"), var(5), alias],
                              "body": returned(nested), "span": []}]}
        body = {"kind": "try", "vars": [var(1)],
                "computation": {"kind": "raise", "class": "throw", "reason": atom("x"), "span": []},
                "body": returned(var(1)), "exception_vars": [var(2), var(3), var(4)],
                "handler": handler, "span": []}
        self.assertIn("REJECTED", self.evaluate(body, rejected=True))

    def test_ordered_exception_token_shadowing_rejects_token_use_but_allows_term(self):
        protected = {"kind": "raise", "class": "throw", "reason": atom("x"), "span": []}
        bind_over_token = {"kind": "bind", "vars": [var(4)],
                           "computation": returned(atom("ordinary")), "span": []}
        token_use = {**bind_over_token,
                     "body": {"kind": "reraise", "exception": var(4), "reason": var(3), "span": []}}
        rejected = {"kind": "try", "vars": [var(1)], "computation": protected,
                    "body": returned(var(1)), "exception_vars": [var(2), var(3), var(4)],
                    "handler": token_use, "span": []}
        self.assertIn("REJECTED", self.evaluate(rejected, rejected=True))

        ordinary_use = {**bind_over_token, "body": returned(var(4))}
        accepted = {**rejected, "handler": ordinary_use}
        self.assertIn("ev-atom ordinary", self.evaluate(accepted))

    def test_raw_exception_token_cannot_escape_as_return_value(self):
        body = {"kind": "try", "vars": [var(1)], "computation":
                {"kind": "raise", "class": "throw", "reason": {"kind": "atom", "value": "x", "span": []}, "span": []},
                "body": returned(var(1)), "exception_vars": [var(2), var(3), var(4)],
                "handler": returned(var(4)), "span": []}
        self.assertIn("REJECTED", self.evaluate(body, rejected=True))

        body["handler"] = returned({"kind": "cons", "head": var(4),
                                     "tail": {"kind": "nil", "span": []}, "span": []})
        self.assertIn("REJECTED", self.evaluate(body, rejected=True))

    def test_malformed_badbool_flag_is_rejected(self):
        body = {"kind": "andalso", "left": returned({"kind": "atom", "value": "false", "span": []}),
                "right": returned({"kind": "atom", "value": "true", "span": []}),
                "badbool": "yes", "span": []}
        self.assertIn("REJECTED", self.evaluate(body, rejected=True))

    def test_handler_exception_escapes_outer_try(self):
        body = {"kind": "try", "vars": [var(1)], "computation":
                {"kind": "raise", "class": "throw", "reason": {"kind": "atom", "value": "first", "span": []}, "span": []},
                "body": returned(var(1)), "exception_vars": [var(2), var(3)],
                "handler": {"kind": "raise", "class": "exit", "reason": {"kind": "atom", "value": "second", "span": []}, "span": []}, "span": []}
        result = self.evaluate(body)
        self.assertIn("error exit", result)
        self.assertIn("ev-atom second", result)

    def test_reraise_preserves_token_class_and_blocks_unknown_token(self):
        exprs = (
            '(do (set *hush* false) (pr (sc.reraise [ev-exception "throw" [ev-atom "old"]] [ev-atom "new"])))',
            '(do (set *hush* false) (pr (sc.reraise [ev-var "opaque"] [ev-atom "new"])))',
        )
        for expr, expected in zip(exprs, ("error throw", "blocked")):
            command = [str(HOST), "eval", "-q"]
            for module in MODULES:
                command.extend(["-l", str(SHEN / "shen" / module)])
            command.extend(["-e", expr])
            result = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=20)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn(expected, result.stdout)

    def test_badbool_mode_preserves_elixir_operator_error_payload(self):
        expr = '(do (set *hush* false) (pr (sc.badbool-error "and" [ev-int "7"] jtrue)))'
        result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"),
                                 "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/control.shen"),
                                 "-e", expr], capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ev-tuple", result.stdout)
        self.assertIn("badbool", result.stdout)

        expr = '(do (set *hush* false) (pr (sc.badbool-error "and" [ev-int "7"] jfalse)))'
        result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"),
                                 "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/control.shen"),
                                 "-e", expr], capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("badarg", result.stdout)
        self.assertIn("ev-int 7", result.stdout)

    def test_symbolic_dynamic_class_blocks(self):
        expr = '(do (set *hush* false) (pr (sc.dynamic-error [ev-var "class"] [ev-atom "reason"])))'
        result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"),
                                 "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/control.shen"),
                                 "-e", expr], capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("blocked", result.stdout)

    def test_original_selective_catch_fixture_validates_with_raw_token_scope(self):
        request = json.loads((ROOT / "test/fixtures/translations/tries.json").read_text())
        with tempfile.TemporaryDirectory(prefix="lynx-shen-control-fixture-") as tmp:
            data = Path(tmp) / "tries.sexp"
            data.write_text(sexp(json_data(request)) + "\n")
            expr = ('(do (set *hush* false) (let Request (lj.decode-json '
                    '(hd (read-from-string-unprocessed (read-file-as-string "' + str(data) + '")))) '
                    'Files (sr.files Request) Def (sr.lookup-def Files "Erlang.tries" "selective_catch" 1) '
                    '(pr (sc.comp! (sr.get Def "body") (sr.binders (sr.array (sr.get Def "params"))) '
                    'Files "Erlang.tries"))))')
            command = [str(HOST), "eval", "-q"]
            for module in MODULES:
                command.extend(["-l", str(SHEN / "shen" / module)])
            command.extend(["-e", expr])
            result = subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=20)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("true", result.stdout)

    def test_strict_xor_evaluates_boolean_pairs_and_rejects_nonbooleans(self):
        for left, right, expected in (
            ("true", "true", "false"),
            ("true", "false", "true"),
            ("false", "true", "true"),
            ("false", "false", "false"),
        ):
            with self.subTest(left=left, right=right):
                self.assertEqual(self.evaluate(remote("xor", atom(left), atom(right))),
                                 f"[ok [ev-atom {expected}]]")
        self.assertEqual(self.evaluate(remote("xor", atom("true"), integer(1))),
                         "[error error [ev-atom badarg]]")

    def test_truth_classification_is_exact(self):
        for term, expected in (("[ev-atom \"true\"]", "yes"),
                               ("[ev-atom \"false\"]", "no"),
                               ("[ev-int \"1\"]", "badbool")):
            expr = f'(do (set *hush* false) (pr (sc.truth [ok {term}])))'
            result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"), "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/control.shen"), "-e", expr], capture_output=True, text=True, cwd=ROOT, timeout=20)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn(expected, result.stdout)

    def test_dynamic_exception_class_mapping(self):
        expr = '(do (set *hush* false) (pr (sc.dynamic-error [ev-atom "throw"] [ev-atom "x"])))'
        result = subprocess.run([str(HOST), "eval", "-q", "-l", str(SHEN / "shen/codec.shen"), "-l", str(SHEN / "shen/runtime.shen"), "-l", str(SHEN / "shen/control.shen"), "-e", expr], capture_output=True, text=True, cwd=ROOT, timeout=20)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("error throw", result.stdout)


if __name__ == "__main__":
    unittest.main()
