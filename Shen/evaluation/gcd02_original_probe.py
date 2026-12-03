#!/usr/bin/env python3
"""Check the unchanged gcd02 law, then an OTP-confirmed false mutation."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/svbench/recursive/gcd.exs"
EXPECT = "divides(checked_gcd(m, n), m)"
MUTANT = "not divides(checked_gcd(m, n), m)"


def check_otp(path, env):
    source = SOURCE.read_text()
    prefix, separator, _ = source.partition('  laws "gcd" do')
    assert separator
    prefix += f'\n  def original_at(m, n), do: {EXPECT}\n'
    prefix += f'  def mutation_at(m, n), do: {MUTANT}\nend\n'
    prefix += """
for m <- 1..20, n <- 1..20 do
  unless SVBench.GcdTest.original_at(m, n), do: raise "original failed for #{m},#{n}"
end
if SVBench.GcdTest.mutation_at(12, 8), do: raise "mutation was not false"
IO.puts("OTP: original true over 1..20 pairs; mutation false at (12, 8)")
"""
    path.write_text(prefix)
    result = subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        raise SystemExit("OTP mutation check failed")
    print("OTP: original true over 1..20 pairs; mutation false at (12, 8)", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker")
    args = parser.parse_args()
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0", LYNX_DEBUG="shen")
    env.pop("LYNX_SHEN_CHECKER", None)
    if args.checker:
        env["LYNX_SHEN_CHECKER"] = args.checker
    with tempfile.NamedTemporaryFile(dir=SOURCE.parent, prefix=".gcd-mutation-", suffix=".exs") as scratch:
        path = Path(scratch.name)
        for mutation in (False, True):
            if mutation:
                check_otp(path, env)
                source = SOURCE.read_text()
                assert source.count("expects: " + EXPECT) == 1
                path.write_text(source.replace("expects: " + EXPECT, "expects: " + MUTANT))
            result = subprocess.run(["mix", "run", str(path if mutation else SOURCE)], cwd=ROOT, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print("false mutation" if mutation else "original",
                  "rejected" if result.returncode else "accepted", flush=True)
            if not mutation and result.returncode:
                print(result.stdout)
                raise SystemExit("original must pass before checking the mutation")
            if mutation and (not result.returncode or
                             "certificate does not prove the original Lynx theorem" not in result.stdout):
                print(result.stdout)
                raise SystemExit("mutation was not rejected by the checker")


if __name__ == "__main__":
    main()
