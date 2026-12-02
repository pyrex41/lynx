#!/usr/bin/env python3
"""Measure Lynx's original examples through Mix and the public law DSL."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time

from benchmark_backends import PROJECT, statistics_for


def shen_source(source, certificate):
    source, backends = re.subn(r"^  use Lynx\.Case$", "  use Lynx.Case, backend: :shen", source, flags=re.M)
    proofs = iter(("(normalize)", certificate.rstrip()))
    def replace_proof(_match):
        lines = "\n".join("      " + line for line in next(proofs).splitlines())
        return 'proof: ~S"""\n' + lines + '\n      """'

    source, replaced = re.subn(r'proof: ~LEAN"""\n.*?\n      """', replace_proof, source, count=2, flags=re.S)
    if backends != 1 or replaced != 2 or "proof: ~LEAN" in source:
        raise ValueError("The original sum example no longer has the expected backend and two proof slots")
    return source


def run_checked(command, environment):
    started = time.perf_counter_ns()
    subprocess.run(command, cwd=PROJECT, env=environment, check=True, stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT, text=True)
    return (time.perf_counter_ns() - started) / 1e6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", choices=("sum", "reverse"), default="sum")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--shen-host", type=Path, required=True)
    parser.add_argument("--shen-native-checker", type=Path, required=True)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    for executable in (args.shen_host, args.shen_native_checker):
        if not executable.is_file() or not os.access(executable, os.X_OK):
            parser.error(f"executable unavailable: {executable}")

    source = PROJECT / "examples" / f"{args.example}.exs"
    proof_name = {"sum": "sum_append", "reverse": "reverse_list"}[args.example]
    certificate = PROJECT / "Shen/proofs" / f"{proof_name}.sexp"
    lean_command = ["mix", "run", "--no-compile", str(source)]
    if args.example == "reverse":
        # Mix has already selected the Shen-only build before evaluating this.
        lean_command = ["mix", "run", "--no-compile", "-e",
                        'System.delete_env("LYNX_BACKEND"); Code.require_file("examples/reverse.exs")']
    env = dict(os.environ, LYNX_BACKEND="shen", MIX_ENV="test", LYNX_CACHE="0")
    for key in ("LYNX_DEBUG", "LYNX_EXPORT", "LYNX_SHEN_CHECKER"):
        env.pop(key, None)

    try:
        run_checked(["mix", "compile"], env)
        with tempfile.TemporaryDirectory(prefix="lynx-sum-benchmark-") as directory:
            shen_example = source
            if args.example == "sum":
                shen_example = Path(directory) / "sum.exs"
                shen_example.write_text(shen_source(source.read_text(), certificate.read_text()))
            shen_command = ["mix", "run", "--no-compile", str(shen_example)]
            shen_env = dict(env, LYNX_SHEN_HOST=str(args.shen_host.resolve()))
            configurations = [
                ("lean", lean_command, env),
                ("shen_host", shen_command, shen_env),
                ("shen_native", shen_command,
                 dict(shen_env, LYNX_SHEN_CHECKER=str(args.shen_native_checker.resolve()))),
            ]

            samples = {name: [] for name, _, _ in configurations}
            for round_number in range(args.rounds + 1):
                offset = round_number % len(configurations)
                for name, command, environment in configurations[offset:] + configurations[:offset]:
                    elapsed = run_checked(command, environment)
                    if round_number:
                        samples[name].append(elapsed)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout or str(error)) from error

    result = {
        "workload": f"examples/{args.example}.exs: {args.example}_empty and {proof_name}",
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "certificate_sha256": hashlib.sha256(certificate.read_bytes()).hexdigest(),
        "measured_boundary": "fresh Mix process, Elixir example compilation, Lynx translation and verification",
        "excluded": "toolchain setup and one initial Mix compile",
        "cache": "verification cache disabled, one untimed warmup per backend",
        "machine": {"platform": platform.platform(), "cpu_count": os.cpu_count()},
        "rounds": args.rounds,
        "results": {name: statistics_for(values) for name, values in samples.items()},
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({name: values["median_ms"] for name, values in result["results"].items()}))


if __name__ == "__main__":
    main()
