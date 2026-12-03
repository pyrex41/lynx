#!/usr/bin/env python3
"""Check the unchanged gcd02 law, then an OTP-confirmed false mutation."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/svbench/recursive/gcd.exs"
EXPECT = "divides(checked_gcd(m, n), m)"
MUTANT = "not divides(checked_gcd(m, n), m)"


def scratch(certificate, mutation):
    source = SOURCE.read_text()
    assert source.count("  use Lynx.Case\n") == 1
    source = source.replace("  use Lynx.Case\n", "  use Lynx.Case, backend: :shen\n")
    source, count = re.subn(r'^    termination_suffix .*?\n', '', source, flags=re.M)
    assert count == 3
    first = source.index("    law gcd01_1(m, n),")
    second = source.index("    law gcd02(m, n),")
    source = source[:first] + source[second:]
    assert source.count("expects: " + EXPECT) == 1
    if mutation:
        source = source.replace("expects: " + EXPECT, "expects: " + MUTANT)
    source, count = re.subn(r'proof: ~LEAN""".*?"""',
                            lambda _: "proof: " + json.dumps(certificate),
                            source, flags=re.S)
    assert count == 1
    return source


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
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--checker")
    args = parser.parse_args()
    env = dict(os.environ, LYNX_CACHE="0", LYNX_DEBUG="shen")
    env.pop("LYNX_SHEN_CHECKER", None)
    if args.checker:
        env["LYNX_SHEN_CHECKER"] = args.checker
    with tempfile.TemporaryDirectory(prefix="gcd02-original-") as tmp:
        path = Path(tmp) / "gcd.exs"
        for mutation in (False, True):
            if mutation:
                check_otp(path, env)
            path.write_text(scratch(args.certificate.read_text(), mutation))
            result = subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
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
