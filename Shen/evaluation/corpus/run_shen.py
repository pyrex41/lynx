#!/usr/bin/env python3
"""Check a shared semantic corpus using the repository's Shen backend."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--cases", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--checker", type=Path)
    args = parser.parse_args()
    os.environ["LYNX_SHEN_HOST"] = str(args.host.resolve())
    os.environ.pop("LYNX_SHEN_CHECKER", None)
    spec = importlib.util.spec_from_file_location("lynx_shen_runner", args.repo / "Shen/scripts/runner.py")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    corpus = json.loads(args.cases.read_text())
    for case in corpus["cases"]:
        for file in case["request"]["files"]:
            for declaration in file["contents"]:
                if declaration.get("kind") == "theorem":
                    if declaration["proof"]["source"] != case["shen_proof"]:
                        raise ValueError(f"Mismatched Shen proof payload in corpus case {case['id']}")
    results = []
    report = {"schema": 1, "purpose": "differential correctness evaluation; elapsed times are not controlled benchmarks",
              "host": str(args.host.resolve()), "host_version": subprocess.check_output([str(args.host), "--version"], text=True).strip(),
              "checker": str(args.checker.resolve()) if args.checker else None,
              "corpus_sha256": hashlib.sha256(args.cases.read_bytes()).hexdigest(),
              "checker_source_sha256": runner.checker_hashes(), "platform": platform.platform(), "results": results}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    for index, case in enumerate(corpus["cases"]):
        start = time.perf_counter()
        try:
            _, record = runner.verify(case["request"], checker=args.checker)
            status = record["status"]
            accepted = status == "verified"
            error = record.get("verdict", {}).get("error")
        except Exception as exc:
            status, accepted, error = "failed", False, str(exc)
        results.append({"id": case["id"], "category": case["category"], "status": status,
                        "accepted": accepted, "expected_law_truth": case["expected_law_truth"],
                        "expected_shen_accepts": case["expected_shen_accepts"],
                        "expected_acceptance_matched": accepted == case["expected_shen_accepts"],
                        "error": error, "elapsed_seconds": time.perf_counter() - start})
        args.out.write_text(json.dumps(report, indent=2, ensure_ascii=True) + "\n")
        if (index + 1) % 20 == 0:
            print(f"checked {index + 1}/{len(corpus['cases'])}", flush=True)
    report["summary"] = {"cases": len(results), "accepted": sum(r["accepted"] for r in results),
                         "false_laws_accepted": sum(r["accepted"] and not r["expected_law_truth"] for r in results),
                         "true_laws_rejected": [r["id"] for r in results if not r["accepted"] and r["expected_law_truth"]],
                         "unexpected_results": [r["id"] for r in results if not r["expected_acceptance_matched"]],
                         "setup_failures": [r["id"] for r in results if r["status"] == "failed"]}
    args.out.write_text(json.dumps(report, indent=2, ensure_ascii=True) + "\n")
    print(json.dumps(report["summary"]))


if __name__ == "__main__":
    main()
