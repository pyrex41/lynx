#!/usr/bin/env python3
"""Run the original McCarthy laws with candidate Shen certificates.

Run under the pinned toolchain:
  bash ../lynx-shen-team python3 Shen/evaluation/mccarthy_original_probe.py

Each law runs separately, with its original requires/expect expression and module
body. Only the backend, Lean-only termination suffix, and proof are changed.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/svbench/recursive/mccarthy91.exs"
LAWS = ("mccarthy91_2", "sat_mccarthy91")


def scratch_source(law, certificate, mutation):
    source = SOURCE.read_text()
    assert source.count("  use Lynx.Case\n") == 1
    source = source.replace("  use Lynx.Case\n", "  use Lynx.Case, backend: :shen\n")
    source, count = re.subn(r'^    termination_suffix .*?\n', '', source, flags=re.M)
    assert count == 1
    pattern = r'    law (\w+)\(x\),\n.*?proof: ~LEAN""".*?"""\n'
    matches = list(re.finditer(pattern, source, flags=re.S))
    assert [m.group(1) for m in matches] == list(LAWS)
    for match in reversed(matches):
        block = match.group()
        if match.group(1) != law:
            replacement = ""
        else:
            if mutation:
                # The unchanged original is true at 101; this mutation is false.
                old = "expects: " + ("f91(x) == 91 or (x > 101 and f91(x) == x - 10)"
                                    if law == LAWS[0] else "x > 101 or f91(x) == 91")
                new = "expects: " + ("f91(x) == 92 or (x > 101 and f91(x) == x - 10)"
                                    if law == LAWS[0] else "x > 101 or f91(x) == 92")
                assert block.count(old) == 1
                block = block.replace(old, new)
            replacement = re.sub(r'proof: ~LEAN""".*?"""',
                                 lambda _: "proof: " + repr_elixir(certificate),
                                 block, flags=re.S)
        source = source[:match.start()] + replacement + source[match.end():]
    return source


def repr_elixir(text):
    # JSON string escaping is also valid for these ASCII certificate strings.
    import json
    return json.dumps(text, ensure_ascii=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificate", type=Path,
                        default=ROOT / "Shen/proofs/svbench_mccarthy91.sexp")
    parser.add_argument("--checker", help="pinned native checker; omit for host")
    args = parser.parse_args()
    certificate = args.certificate.read_text()
    env = os.environ.copy()
    env["LYNX_CACHE"] = "0"
    env.pop("LYNX_SHEN_CHECKER", None)
    if args.checker:
        env["LYNX_SHEN_CHECKER"] = args.checker
    with tempfile.TemporaryDirectory(prefix="mccarthy-original-") as tmp:
        for mutation in (False, True):
            for law in LAWS:
                path = Path(tmp) / (law + ".exs")
                path.write_text(scratch_source(law, certificate, mutation))
                result = subprocess.run(["mix", "run", str(path)], cwd=ROOT, env=env,
                                        text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                if result.returncode and "certificate does not prove the original Lynx theorem" not in result.stdout:
                    print(result.stdout)
                    raise SystemExit(f"{law}: probe failed before certificate judgment")
                verdict = "accepted" if result.returncode == 0 else "rejected"
                print(f"{law} {'false mutation' if mutation else 'original'}: {verdict}",
                      flush=True)
                if not mutation and result.returncode != 0:
                    raise SystemExit("original law was not proved; mutation not checked")
                if mutation and result.returncode == 0:
                    raise SystemExit("unsound acceptance of false mutation")


if __name__ == "__main__":
    main()
