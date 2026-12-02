"""Exact live-source comparison for scoped raw exception token clauses."""
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[2]
CLAUSES = {
    "try-validation": ("control.shen", "sc.comp-kind!", "try", "exception_token_try_validation.shen"),
    "raise-dynamic-validation": ("control.shen", "sc.comp-kind!", "raise_dynamic", "exception_token_raise_dynamic_validation.shen"),
    "stacktrace-validation": ("control.shen", "sc.comp-kind!", "stacktrace", "exception_token_stacktrace_validation.shen"),
    "reraise-validation": ("control.shen", "sc.comp-kind!", "reraise", "exception_token_reraise_validation.shen"),
    "exception-check": ("control.shen", "sc.exception!", None, "exception_token_exception_check.shen"),
    "token-bound": ("control.shen", "sc.token-bound?", None, "exception_token_token_bound.shen"),
    "handler-env": ("control.shen", "sc.handler-env", None, "exception_token_handler_env.shen"),
    "after-try": ("control.shen", "sc.after-try", None, "exception_token_after_try.shen"),
    "eval-return": ("control.shen", "sc.eval-return", None, "exception_token_eval_return.shen"),
    "has-exception-token": ("control.shen", "sc.has-exception-token?", None, "exception_token_has_exception.shen"),
    "values-have-token": ("control.shen", "sc.values-have-token?", None, "exception_token_values_have.shen"),
    "value-kind": ("control.shen", "sc.value-kind!", None, "exception_token_value_kind.shen"),
    "values-validation": ("control.shen", "sc.values!", None, "exception_token_values_validation.shen"),
    "stacktrace": ("control.shen", "sc.stacktrace", None, "exception_token_stacktrace.shen"),
    "reraise": ("control.shen", "sc.reraise", None, "exception_token_reraise.shen"),
    "raise-dynamic-eval": ("control.shen", "sc.eval-kind", "raise_dynamic", "exception_token_raise_dynamic_eval.shen"),
    "stacktrace-eval": ("control.shen", "sc.eval-kind", "stacktrace", "exception_token_stacktrace_eval.shen"),
    "reraise-eval": ("control.shen", "sc.eval-kind", "reraise", "exception_token_reraise_eval.shen"),
    "term-bound": ("runtime.shen", "sr.term-bound?", None, "exception_token_term_bound.shen"),
}
MUTATIONS = {
    "try-validation": (
        'Arity (sr.require (or (= (length EV) 2) (= (length EV) 3))',
        'Arity (sr.require (= (length EV) 3)',
    ),
    "raise-dynamic-validation": (
        '(sc.exception! (sr.get Node "exception") Env)',
        '(sc.value! (sr.get Node "exception") Env)',
    ),
    "stacktrace-validation": (
        '(sc.exception! (sr.get Node "exception") Env)',
        '(sc.value! (sr.get Node "exception") Env)',
    ),
    "reraise-validation": (
        '(sc.exception! (sr.get Node "exception") Env)',
        '(sc.value! (sr.get Node "exception") Env)',
    ),
    "exception-check": (
        '(sr.require (sc.token-bound? Id Env)',
        '(sr.require true',
    ),
    "token-bound": ('Id [Id | _] -> false', 'Id [Id | _] -> true'),
    "handler-env": (
        '[(sr.binder Token) [sc-exception-token]]',
        '[(sr.binder Token) Reason]',
    ),
    "after-try": ('E [ev-exception Class Reason]', 'E Reason'),
    "eval-return": (
        '[blocked "raw exception token escaped"] [ok Value]',
        '[ok Value] [ok Value]',
    ),
    "has-exception-token": ('[ev-exception _ _] -> true', '[ev-exception _ _] -> false'),
    "values-have-token": (
        '(or (sc.has-exception-token? V) (sc.values-have-token? Vs))',
        '(sc.has-exception-token? V)',
    ),
    "value-kind": (
        '(sr.require (sr.term-bound? Id Env)',
        '(sr.require true',
    ),
    "values-validation": (
        '(and (sc.value! N Env) (sc.values! Ns Env))',
        '(sc.values! Ns Env)',
    ),
    "stacktrace": ('[ev-exception _ _] -> [ok [ev-nil]]', '[ev-exception _ _] -> [blocked "bad"]'),
    "reraise": ('[ev-exception Class _] Reason -> [error Class Reason]',
                '[ev-exception Class _] Reason -> [error "error" Reason]'),
    "term-bound": ('Id [[Id [sc-exception-token]] | _] -> false',
                   'Id [[Id [sc-exception-token]] | _] -> true'),
    "raise-dynamic-eval": (
        '(sc.dynamic-error Class Reason)',
        '(sc.dynamic-error Class Exception)',
    ),
    "stacktrace-eval": (
        '(sc.stacktrace (sr.eval-value (sr.get Node "exception") Env))',
        '(sc.stacktrace (sr.eval-value (sr.get Node "reason") Env))',
    ),
    "reraise-eval": (
        '(sr.eval-value (sr.get Node "reason") Env))',
        '(sr.eval-value (sr.get Node "exception") Env))',
    ),
}


def extract_definition(source: str, name: str) -> str:
    marker = f"(define {name}\n"
    start = source.find(marker)
    if start < 0:
        raise AssertionError(f"missing Shen definition {name}")
    depth = 0
    in_string = False
    escaped = False
    for index in range(start, len(source)):
        char = source[index]
        if in_string:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
        elif char == '"':
            in_string = True
        elif char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return source[start : index + 1]
    raise AssertionError(f"unterminated Shen definition {name}")


def extract_branch(source: str, definition: str, branch: str) -> str:
    definition_text = extract_definition(source, definition)
    lines = definition_text.splitlines()
    start = next((i for i, line in enumerate(lines)
                  if line.startswith(f'  "{branch}" ')), None)
    if start is None:
        raise AssertionError(f"missing {definition} branch {branch}")
    end = next((i for i in range(start + 1, len(lines))
                if lines[i].startswith("  ") and not lines[i].startswith("    ")
                and lines[i].strip()), len(lines))
    return "\n".join(lines[start:end]).rstrip()


def extract(source: str, name: str) -> str:
    _source_file, definition, branch, _snapshot = CLAUSES[name]
    if branch is None:
        return extract_definition(source, definition)
    return extract_branch(source, definition, branch)


class ExceptionTokenSourceTest(unittest.TestCase):
    def test_live_exception_clauses_match_frozen_kernel_inputs(self):
        for name, (source_file, _definition, _branch, snapshot_file) in CLAUSES.items():
            with self.subTest(clause=name):
                live = (ROOT / "Shen/shen" / source_file).read_text()
                snapshot = (ROOT / "Shen/shen" / snapshot_file).read_text().rstrip("\n")
                self.assertEqual(extract(live, name), snapshot)


if __name__ == "__main__":
    unittest.main()
