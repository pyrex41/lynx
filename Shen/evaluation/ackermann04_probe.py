"""Host/native checks for the isolated Ackermann lower-bound certificate."""
import os
from pathlib import Path
import subprocess

if not str(Path.cwd()).startswith("/tmp/teams-"):
    raise SystemExit("Run only in the pinned wrapper's disposable container copy.")

example = Path("examples/svbench/recursive/ackermann04_shen_probe.exs")
certificate = Path("Shen/proofs/svbench_ackermann04.sexp")
env = dict(os.environ, LYNX_BACKEND="shen", MIX_ENV="test")


def check(label, expected):
    result = subprocess.run(
        ["mix", "run", str(example)], env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(f"{label}: {'accepted' if result.returncode == 0 else 'rejected'}")
    if (result.returncode == 0) != expected:
        print(result.stdout)
        raise SystemExit(f"Unexpected result for {label}")


def mutation(path, old, new, label):
    original = path.read_text()
    if original.count(old) != 1:
        raise SystemExit(f"Mutation target is not unique: {label}")
    try:
        path.write_text(original.replace(old, new))
        check(label, False)
    finally:
        path.write_text(original)


check("original", True)
subprocess.run(
    ["elixir", "-e", r'''
      clauses = File.read!("examples/svbench/recursive/ackermann04_shen_probe.exs")
        |> String.split("\n")
        |> Enum.filter(&String.starts_with?(&1, "  def ackermann("))
        |> Enum.join("\n")
      Code.compile_string("defmodule AckOriginal do\n" <> clauses <> "\nend")
      Code.compile_string("defmodule AckMutant do\n" <>
        String.replace(clauses, "n + 1", "n - 1") <> "\nend")
      true = AckOriginal.ackermann(2, 0) >= 3
      false = AckMutant.ackermann(2, 0) >= 3
      IO.puts("OTP #{System.otp_release()}: false base case violates ackermann04")
    '''],
    env=env, check=True,
)
mutation(example, "n + 1", "n - 1", "false base case")
mutation(
    certificate,
    '(use-strong-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))',
    '(use-strong-induction-hypothesis (ev-var "q"))',
    "nondecreasing induction index",
)
