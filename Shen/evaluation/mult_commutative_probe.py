#!/usr/bin/env python3
"""Check the original law and genuine expectation and implementation mutations."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/svbench/recursive/mult_commutative.exs"
EXPECT = "not (mult(m, n) != mult(n, m) and m > 0 and n > 0)"
MUTANT = "not (mult(m, n) != mult(n, m) + 1 and m > 0 and n > 0)"
FUNCTION = "def mult(n, m), do: n + mult(n, m - 1)"
MUTANT_FUNCTION = "def mult(n, m), do: n + 1 + mult(n, m - 1)"


def source_for(certificate, mutation):
    source = SOURCE.read_text()
    assert source.count("  use Lynx.Case\n") == 1
    source = source.replace("  use Lynx.Case\n", "  use Lynx.Case, backend: :shen\n")
    source, count = re.subn(r'^    termination_suffix .*?\n', '', source, flags=re.M)
    assert count == 1 and source.count("expects: " + EXPECT) == 1 and source.count(FUNCTION) == 1
    if mutation == "expectation":
        source = source.replace("expects: " + EXPECT, "expects: " + MUTANT)
    elif mutation == "implementation":
        source = source.replace(FUNCTION, MUTANT_FUNCTION)
    import json
    source, count = re.subn(r'proof: ~LEAN""".*?"""',
                            lambda _: "proof: " + json.dumps(certificate),
                            source, flags=re.S)
    assert count == 1
    return source


def check_otp(path, env, mutation):
    source = SOURCE.read_text()
    prefix, separator, _ = source.partition('  laws "MultCommutative" do')
    assert separator
    if mutation == "implementation":
        assert prefix.count(FUNCTION) == 1
        prefix = prefix.replace(FUNCTION, MUTANT_FUNCTION)
    prefix += f"\n  def original_at(m, n), do: {EXPECT}\n"
    expression = MUTANT if mutation == "expectation" else EXPECT
    prefix += f"  def mutation_at(m, n), do: {expression}\nend\n"
    prefix += """
if SVBench.MultCommutativeTest.mutation_at(2, 3), do: raise "mutation was not false"
IO.puts("OTP: mutation false at (2, 3)")
"""
    path.write_text(prefix)
    result = subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        raise SystemExit("OTP mutation check failed")
    print(f"OTP: {mutation} mutation false at (2, 3)", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--checker")
    args = parser.parse_args()
    env = dict(os.environ, LYNX_CACHE="0", LYNX_DEBUG="shen")
    env.pop("LYNX_SHEN_CHECKER", None)
    if args.checker:
        env["LYNX_SHEN_CHECKER"] = args.checker
    with tempfile.TemporaryDirectory(prefix="mult-original-") as tmp:
        path = Path(tmp) / "mult_commutative.exs"
        for mutation in (None, "expectation", "implementation"):
            if mutation:
                check_otp(path, env, mutation)
            path.write_text(source_for(args.certificate.read_text(), mutation))
            result = subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(f"{mutation} mutation" if mutation else "original",
                  "rejected" if result.returncode else "accepted", flush=True)
            if not mutation and result.returncode:
                print(result.stdout)
                raise SystemExit("original must pass before testing mutation")
            if mutation and (not result.returncode or
                             "certificate does not prove the original Lynx theorem" not in result.stdout):
                print(result.stdout)
                raise SystemExit("mutation was not rejected by the checker")


if __name__ == "__main__":
    main()
