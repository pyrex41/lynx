"""Check the Ackermann certificate and adversarial mutations in a disposable copy."""
import os
from pathlib import Path
import subprocess

if not str(Path.cwd()).startswith("/tmp/teams-"):
    raise SystemExit("Run only in the pinned wrapper's disposable container copy.")

example = Path("examples/svbench/recursive/ackermann_shen_probe.exs")
certificate = Path("Shen/proofs/svbench_ackermann01_2.sexp")
env = dict(os.environ, LYNX_BACKEND="shen", MIX_ENV="test")


def check(label, expected):
    result = subprocess.run(
        ["mix", "run", str(example)], env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    ok = result.returncode == 0
    print(f"{label}: {'accepted' if ok else 'rejected'}")
    if ok != expected:
        print(result.stdout)
        raise SystemExit(f"Unexpected result for {label}")


def mutation(path, old, new, label, occurrences=1):
    original = path.read_text()
    if original.count(old) != occurrences:
        raise SystemExit(f"Unexpected mutation target count: {label}")
    try:
        path.write_text(original.replace(old, new, 1))
        check(label, False)
    finally:
        path.write_text(original)


check("original", True)
subprocess.run(
    ["elixir", "-e", r'''
      clauses = File.read!("examples/svbench/recursive/ackermann_shen_probe.exs")
        |> String.split("\n")
        |> Enum.filter(&String.starts_with?(&1, "  def ackermann("))
        |> Enum.join("\n")
      Code.compile_string("defmodule AckOriginal do\n" <> clauses <> "\nend")
      Code.compile_string("defmodule AckMutant do\n" <>
        String.replace(clauses, "n + 1", "n - 1") <> "\nend")
      true = AckOriginal.ackermann(0, 0) >= 0
      false = AckMutant.ackermann(0, 0) >= 0
      IO.puts("OTP #{System.otp_release()}: false base case makes the original law false")
    '''],
    env=env, check=True,
)
mutation(example, "n + 1", "n - 1", "false base case")
mutation(
    certificate,
    '(use-strong-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))',
    '(use-strong-induction-hypothesis (ev-var "q"))',
    "nondecreasing inner hypothesis",
)
mutation(
    certificate,
    '(use-strong-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))',
    '(use-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))',
    "wrong inner hypothesis kind",
)
mutation(
    certificate,
    '(use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))',
    '(use-induction-hypothesis (ev-var "p"))',
    "nondecreasing outer hypothesis",
    occurrences=2,
)
