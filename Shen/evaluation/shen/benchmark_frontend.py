#!/usr/bin/env python3
"""Measure Lynx's original examples through Mix and the public law DSL."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import time

from benchmark_backends import PROJECT, statistics_for

EXAMPLES = {
    "sum": ("sum.exs", "sum_append", "sum_empty and sum_append"),
    "reverse": ("reverse.exs", "reverse_list", "reverse_empty and reverse_list"),
    "string": ("elixir/string.exs", "string_next_codepoint", "next_codepoint_recovers_prefix"),
    "queue": ("otp/queue.exs", "queue_structural",
              "reverse_involution, reverse_exchanges_ends, and front_insert_peek"),
}


def run_checked(command, environment):
    started = time.perf_counter_ns()
    subprocess.run(command, cwd=PROJECT, env=environment, check=True, stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT, text=True)
    return (time.perf_counter_ns() - started) / 1e6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", choices=EXAMPLES, default="sum")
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

    filename, proof_name, laws = EXAMPLES[args.example]
    source = PROJECT / "examples" / filename
    certificate = PROJECT / "Shen/proofs" / f"{proof_name}.sexp"
    # Mix selects the build before evaluating the example's backend.
    lean_setup = 'System.delete_env("LYNX_BACKEND"); '
    if args.example == "queue":
        lean_setup += "ExUnit.start(exclude: [module: QueueProofsTest]); "
    lean_command = ["mix", "run", "--no-compile", "-e",
                    lean_setup + f'Code.require_file("examples/{filename}")']
    shen_command = ["mix", "run", "--no-compile", str(source)]
    env = dict(os.environ, LYNX_BACKEND="shen", MIX_ENV="test", LYNX_CACHE="0")
    for key in ("LYNX_DEBUG", "LYNX_EXPORT", "LYNX_SHEN_CHECKER"):
        env.pop(key, None)

    try:
        run_checked(["mix", "compile"], env)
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
        "workload": f"examples/{filename}: {laws}",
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
