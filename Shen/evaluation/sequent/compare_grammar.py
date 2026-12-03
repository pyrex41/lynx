#!/usr/bin/env python3
"""Compare the inert reader with Shen-YACC's finite proof grammar."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, default=ROOT / "Shen/.tools/shen-jit/build/shen-jit")
    args = parser.parse_args()
    command = [str(args.host.resolve()), "eval", "-q", "-l", str(HERE / "grammar.shen")]
    cases = json.loads((HERE / "cases.json").read_text())["cases"]
    results = []
    with tempfile.TemporaryDirectory(prefix="sequent-grammar-") as directory:
        for case in cases:
            path = Path(directory) / "proof.sexp"
            path.write_text(case["input"], encoding="utf-8")
            results.append(compare(case["id"], command, path))
    print(json.dumps(results, indent=2))


def compare(case_id, command, path):
    text = f"(read-file-as-string {json.dumps(str(path))})"
    record = {"id": case_id}
    for name, expression in (
        ("reader", f"(sequent-proof-form-data (read-from-string-unprocessed {text}))"),
        ("yacc", f"(parse-sequent-source {text})"),
    ):
        result = subprocess.run(
            command + ["-e", "(define sequent-proof-form-data [Only] -> Only "
                       '_ -> (simple-error "expected exactly one inert data form"))',
                       "-e", f'(do (set *hush* false) (trap-error (do {expression} accepted) '
                       '(/. Error (error-to-string Error))))'],
            check=True, capture_output=True, text=True, timeout=20,
        )
        record[name] = result.stdout.strip().splitlines()[-1]
    return record


if __name__ == "__main__":
    main()
