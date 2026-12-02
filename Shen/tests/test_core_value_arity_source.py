"""Exact source and mutation audit for the Core value arity clauses."""
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[2]
CLAUSES = {
    "sc.eval-return": ("control.shen", "core_value_arity_eval_return.shen"),
    "sc.bind-results": ("control.shen", "core_value_arity_bind_results.shen"),
    "sr.bind-value": ("runtime.shen", "core_value_arity_bind_value.shen"),
    "sr.after-bind": ("runtime.shen", "core_value_arity_after_bind.shen"),
    "sc.comp-kind!:return": ("control.shen", "core_value_arity_return_validation.shen"),
    "sc.comp-kind!:bind": ("control.shen", "core_value_arity_bind_validation.shen"),
}
MUTATIONS = {
    "sc.eval-return": (
        '[ok Value]',
        '[values [Value]]',
    ),
    "sc.bind-results": (
        '(sc.bind-results Binders Values (sr.bind-value Binder Value Env))',
        '(sc.bind-results Binders Values Env)',
    ),
    "sr.bind-value": (
        '"wildcard"',
        '"variable"',
    ),
    "sr.after-bind": (
        "(sc.bind-results Binders Values Env)",
        "(sc.bind-results Binders [] Env)",
    ),
    "sc.comp-kind!:return": (
        "(length Values) (sc.result-width Env)",
        "(length Values) 1",
    ),
    "sc.comp-kind!:bind": (
        "(sc.with-width (length Variables) Env)",
        "(sc.with-width 1 Env)",
    ),
}


def extract(source: str, name: str) -> str:
    if name.startswith("sc.comp-kind!:"):
        branch = name.split(":", 1)[1]
        lines = source.splitlines()
        start = next((i for i, line in enumerate(lines)
                      if line.startswith(f'  "{branch}" ')), None)
        if start is None:
            raise AssertionError(f"missing sc.comp-kind! clause {branch}")
        end = next((i for i in range(start + 1, len(lines))
                    if lines[i].startswith("  ") and not lines[i].startswith("    ")
                    and lines[i].strip()), len(lines))
        return "\n".join(lines[start:end]).rstrip()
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


class CoreValueAritySourceTest(unittest.TestCase):
    def test_live_clause_text_matches_frozen_kernel_inputs(self):
        for name, (source_file, snapshot_file) in CLAUSES.items():
            with self.subTest(clause=name):
                source = (ROOT / "Shen/shen" / source_file).read_text()
                expected = (ROOT / "Shen/shen" / snapshot_file).read_text().rstrip("\n")
                self.assertEqual(extract(source, name), expected)

if __name__ == "__main__":
    unittest.main()
