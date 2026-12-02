#!/usr/bin/env python3
"""Compare uncached verifier protocols on the same original three sum laws.

Cold means a fresh verifier process with already-built libraries and warm OS
file caches. Warm means repeated requests to a retained verifier process; the
Shen adapter still starts its checker for each request, as the product does.
The source program and theorem predicates are identical; proof languages differ.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import platform
import selectors
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PROJECT = Path(os.environ.get("LYNX_EVAL_REPO", Path(__file__).resolve().parents[3])).resolve()
BASE = PROJECT.parent
sys.path.insert(0, str(HERE.parent / "lean"))
import protocol


class Runner(protocol.LeanRunner):
    def __init__(self, command, env, cwd):
        self.started_ns = time.perf_counter_ns()
        self.process = subprocess.Popen(command, cwd=cwd, env=env,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ, "stdout")
        self.selector.register(self.process.stderr, selectors.EVENT_READ, "stderr")
        self.buffer = b""
        self.stderr = b""


def statistics_for(values):
    ordered = sorted(values)
    return {"samples": len(values), "median_ms": statistics.median(values),
            "min_ms": min(values), "max_ms": max(values),
            "p95_ms": ordered[min(len(ordered)-1, int(.95*len(ordered)))],
            "samples_ms": values}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--include-lean", action="store_true")
    parser.add_argument("--current-only", action="store_true",
                        help="benchmark only Shen/JIT 0.13 host, its Yggdrasil checker, and Lean")
    parser.add_argument("--shen-host", type=Path,
                        default=Path(os.environ.get("LYNX_SHEN_HOST",
                            PROJECT / "Shen/.tools/shen-jit/build/shen-jit")),
                        help="explicit Shen/JIT 0.13 host executable")
    parser.add_argument("--shen-native-checker", type=Path,
                        default=Path(os.environ.get("LYNX_SHEN_CHECKER",
                            PROJECT / "Shen/build/checker/lynx-shen-checker")),
                        help="explicit Yggdrasil checker executable passed as LYNX_SHEN_CHECKER")
    parser.add_argument("--output", type=Path, default=HERE / "benchmark-results.json")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    # Historical baseline is optional in the repository package. If present,
    # record its digest and never allow this run to replace it.
    baseline_path = HERE / "benchmark-results-baseline.json"
    baseline_sha256 = hashlib.sha256(baseline_path.read_bytes()).hexdigest() if baseline_path.is_file() else None
    if args.output.resolve() == baseline_path.resolve():
        parser.error("--output must not overwrite immutable benchmark-results-baseline.json")
    fixture = PROJECT / "test/fixtures/translations/sum.json"
    lean_request = json.loads(fixture.read_text())
    lean_request.update(command="verify", options={})
    shen_request = copy.deepcopy(lean_request)
    certificates = {
        "sum_empty": "(normalize)",
        "sum_singleton": '(cases-integer "x" (normalize) (vacuous))',
        "sum_empty_again": '(use "Erlang.sum.laws" "sum_empty" 0)',
    }
    for file in shen_request["files"]:
        for declaration in file["contents"]:
            if declaration.get("kind") == "theorem":
                declaration["proof"]["source"] = certificates[declaration["name"]]
    # Independently ensure that only theorem proof strings differ.
    def erase_proofs(request):
        result = copy.deepcopy(request)
        for file in result["files"]:
            for declaration in file["contents"]:
                declaration.pop("proof", None)
        return result
    assert erase_proofs(lean_request) == erase_proofs(shen_request)

    configurations = []
    base_env = dict(os.environ)
    base_env.pop("LYNX_SHEN_CHECKER", None)
    base_env["SHEN_JIT_MAX_HEAP"] = "1G"
    toolchains = ([("0.13", args.shen_host.resolve(), args.shen_native_checker.resolve())]
                 if args.current_only else [
        ("0.11", BASE / "toolchains/shen-jit/build/shen-jit", PROJECT / "Shen/build/checker/lynx-shen-checker"),
        ("0.13", args.shen_host.resolve(), args.shen_native_checker.resolve()),
    ])
    for version, host, native in toolchains:
        if not host.is_file() or not os.access(host, os.X_OK):
            parser.error(f"Shen/JIT {version} host is not executable: {host}")
        for kind in ["host", "yggdrasil"]:
            env = dict(base_env, LYNX_SHEN_HOST=str(host))
            if kind == "yggdrasil":
                if not native.is_file() or not os.access(native, os.X_OK):
                    parser.error(f"Shen Yggdrasil checker is not executable: {native}")
                env["LYNX_SHEN_CHECKER"] = str(native)
            configurations.append({"name": f"shen_jit_{version}_{kind}",
                "command": [sys.executable, str(PROJECT / "Shen/scripts/runner.py"), "--stdio"],
                "env": env, "cwd": PROJECT, "request": shen_request,
                "version": subprocess.check_output([str(host), "--version"], text=True).strip()})
    if args.include_lean or args.current_only:
        configurations.append({"name": "lean_4.36.0", "command": [str(protocol.RUNNER)],
            "env": protocol.environment(), "cwd": PROJECT / "Lean",
            "request": lean_request, "version": "Lean 4.36.0"})

    samples = {entry["name"]: {"fresh_process": [], "retained_process": []}
               for entry in configurations}
    def checked(runner, entry):
        result = runner.request(entry["request"])
        reports = [m for m in result["messages"] if "module" in m]
        assert len(reports) == len(lean_request["files"]), result
        assert all(m["status"] == "ok" and not m.get("cached", False) for m in reports), result
        assert sum(len(m.get("theorems", [])) for m in reports) == 3, result
        return result

    # Untimed warmup populates file caches without keeping any proof results.
    for entry in configurations:
        with Runner(entry["command"], entry["env"], entry["cwd"]) as runner:
            checked(runner, entry)
    for round_number in range(args.rounds):
        ordered = configurations[round_number % len(configurations):] + configurations[:round_number % len(configurations)]
        for entry in ordered:
            with Runner(entry["command"], entry["env"], entry["cwd"]) as runner:
                result = checked(runner, entry)
                samples[entry["name"]]["fresh_process"].append(result["process_to_response_ms"])

    retained = {entry["name"]: Runner(entry["command"], entry["env"], entry["cwd"])
                for entry in configurations}
    try:
        for entry in configurations:
            checked(retained[entry["name"]], entry)
        for round_number in range(args.rounds):
            ordered = configurations[round_number % len(configurations):] + configurations[:round_number % len(configurations)]
            for entry in ordered:
                result = checked(retained[entry["name"]], entry)
                samples[entry["name"]]["retained_process"].append(result["request_ms"])
    finally:
        for runner in retained.values():
            runner.close()

    result = {
        "workload": "original upstream sum.json: 6 function definitions, 3 laws",
        "fixture_sha256": hashlib.sha256(fixture.read_bytes()).hexdigest(),
        "checker_source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in sorted((PROJECT / "Shen/shen").glob("*.shen"))},
        "protocol_adapter_sha256": hashlib.sha256((PROJECT / "Shen/scripts/runner.py").read_bytes()).hexdigest(),
        "lean_runner_sha256": hashlib.sha256(protocol.RUNNER.read_bytes()).hexdigest()
                               if args.include_lean or args.current_only else None,
        "native_checker_sha256": hashlib.sha256(args.shen_native_checker.read_bytes()).hexdigest(),
        "comparison_baseline": {"path": str(baseline_path), "sha256": baseline_sha256,
                                "immutable": True},
        "program_and_predicates_identical": True, "only_proof_payloads_differ": True,
        "measured_boundary": "JSON verification protocol; includes verifier startup for fresh_process, excludes toolchain build and shared Erlang/Elixir frontend",
        "cache": "proof result cache unused; OS file caches warmed",
        "machine": {"platform": platform.platform(), "cpu_count": os.cpu_count()},
        "rounds": args.rounds,
        "results": {name: {mode: statistics_for(values) for mode, values in modes.items()}
                    for name, modes in samples.items()},
        "configuration": [{"name": x["name"], "version": x["version"], "command": x["command"]}
                          for x in configurations],
        "limitations": ["Small common subset only; does not measure general proof search or induction",
                        "Shen fixed certificate checker and Lean kernel provide different trust guarantees",
                        "Existing Shen adapter re-launches checker per request, even in retained_process mode",
                        "Single virtual machine, not a controlled hardware benchmark"],
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({name: {mode: data["median_ms"] for mode, data in modes.items()}
                      for name, modes in result["results"].items()}, indent=2), flush=True)


if __name__ == "__main__":
    main()
