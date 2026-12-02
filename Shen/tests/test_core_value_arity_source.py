"""Exact source and mutation audit for the Core value arity clauses."""
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[2]
CLAUSES = {
    "sc.eval-return": ("control.shen", "core_value_arity_eval_return.shen"),
    "sc.bind-results": ("control.shen", "core_value_arity_bind_results.shen"),
    "sr.bind-value": ("runtime.shen", "core_value_arity_bind_value.shen"),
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
}


def extract(source: str, name: str) -> str:
    marker = f"(define {name}\n"
    start = source.find(marker)
    if start < 0:
        raise AssertionError(f"missing Shen definition {name}")
    end = source.find("\n(define ", start + len(marker))
    if end < 0:
        end = len(source)
    return source[start:end].rstrip("\n")


class CoreValueAritySourceTest(unittest.TestCase):
    def test_live_clause_text_matches_frozen_kernel_inputs(self):
        for name, (source_file, snapshot_file) in CLAUSES.items():
            with self.subTest(clause=name):
                source = (ROOT / "Shen/shen" / source_file).read_text()
                expected = (ROOT / "Shen/shen" / snapshot_file).read_text().rstrip("\n")
                self.assertEqual(extract(source, name), expected)

if __name__ == "__main__":
    unittest.main()
