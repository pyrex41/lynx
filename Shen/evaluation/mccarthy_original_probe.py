#!/usr/bin/env python3
"""Run the original McCarthy laws and reject false mutations.

Run under the pinned toolchain:
  bash ../lynx-shen-team python3 Shen/evaluation/mccarthy_original_probe.py

The example selects its own Shen certificates. Only the expected expression
changes in each mutation.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/svbench/recursive/mccarthy91.exs"
LAWS = ("mccarthy91_2", "sat_mccarthy91")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker", help="pinned native checker; omit for host")
    args = parser.parse_args()
    env = dict(os.environ, LYNX_BACKEND="shen", LYNX_CACHE="0")
    env.pop("LYNX_SHEN_CHECKER", None)
    if args.checker:
        env["LYNX_SHEN_CHECKER"] = args.checker

    def run(path):
        return subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    result = run(SOURCE)
    if result.returncode:
        raise SystemExit(result.stdout)
    print("Both original McCarthy laws accepted", flush=True)
    source = SOURCE.read_text()
    expectations = (
        "expects: f91(x) == 91 or (x > 101 and f91(x) == x - 10)",
        "expects: x > 101 or f91(x) == 91",
    )
    for law, original in zip(LAWS, expectations):
        assert source.count(original) == 1
        with tempfile.NamedTemporaryFile(
            mode="w", dir=SOURCE.parent, prefix=".mccarthy-mutation-", suffix=".exs"
        ) as scratch:
            scratch.write(source.replace(original, original.replace("== 91", "== 92")))
            scratch.flush()
            result = run(scratch.name)
        if not result.returncode or f"laws.{law}/1" not in result.stdout or (
            "certificate does not prove the original Lynx theorem" not in result.stdout
        ):
            raise SystemExit(result.stdout or f"{law}: false mutation was accepted")
        print(f"{law} false mutation: rejected", flush=True)


if __name__ == "__main__":
    main()
