#!/usr/bin/env python3
"""Summarize the shared corpus without treating tests as a soundness proof."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def indexed(rows):
    result = {row["id"]: row for row in rows}
    if len(result) != len(rows):
        raise ValueError("Duplicate case IDs in evaluation input")
    return result


def is_lean_goal_failure(diagnostic):
    if not (diagnostic.get("declaration") or "").startswith("law/"):
        return False
    message = diagnostic.get("message", "")
    # A theorem location alone also matches parser errors and misspelled names.
    return message.startswith(("unsolved goals", "Tactic `rfl` failed:"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=HERE / "corpus/combined-cases.json")
    parser.add_argument("--lean", type=Path, default=HERE / "lean/combined-results.json")
    parser.add_argument("--host", type=Path, default=HERE / "corpus/shen-host-results.json")
    parser.add_argument("--native", type=Path, default=HERE / "corpus/shen-native-results.json")
    parser.add_argument("--out", type=Path, default=HERE / "consistency-v2.json")
    args = parser.parse_args()
    cases = indexed(read(args.corpus)["cases"])
    reports = {name: read(path) for name, path in
               (("lean", args.lean), ("shen_host", args.host), ("shen_native", args.native))}
    results = {name: indexed(report["results"]) for name, report in reports.items()}
    corpus_hash = digest(args.corpus)
    for name, report in reports.items():
        if set(results[name]) != set(cases):
            raise ValueError(f"Incomplete or extra cases: {name}")
        if report.get("corpus_sha256") != corpus_hash:
            raise ValueError(f"Report is bound to a different corpus: {name}")
    if reports["shen_host"]["checker_source_sha256"] != reports["shen_native"]["checker_source_sha256"]:
        raise ValueError("Shen host and native reports use different checker sources")

    summaries = {}
    for name, rows in results.items():
        summaries[name] = {
            "accepted": sum(row["accepted"] for row in rows.values()),
            "rejected": sum(not row["accepted"] for row in rows.values()),
            "false_laws_accepted": [key for key, row in rows.items()
                                    if row["accepted"] and not cases[key]["expected_law_truth"]],
            "true_laws_rejected": [key for key, row in rows.items()
                                   if not row["accepted"] and cases[key]["expected_law_truth"]],
        }
    bad_lean_negative = []
    for key, case in cases.items():
        if case["expected_law_truth"]:
            continue
        messages = results["lean"][key]["messages"]
        source = [m for m in messages if "module" in m and not m["module"].endswith(".laws")]
        errors = [d for m in messages for d in m.get("diagnostics", []) if d.get("severity") == "error"]
        if (not source or any(m["status"] != "ok" for m in source)
                or not errors or any(not is_lean_goal_failure(d) for d in errors)
                or messages[-1].get("status") != "done"):
            bad_lean_negative.append(key)
    bad_shen_rejections = {}
    for name in ("shen_host", "shen_native"):
        bad_shen_rejections[name] = [key for key, row in results[name].items()
            if not row["accepted"] and
            (row["status"] != "rejected" or not row.get("error", "").startswith(
                "certificate does not prove the original Lynx theorem:"))]
    mismatches = [key for key in cases if len({results[name][key]["accepted"] for name in results}) != 1]
    all_expected = not mismatches and not bad_lean_negative and not any(bad_shen_rejections.values())
    all_expected = all_expected and all(not s["false_laws_accepted"] and not s["true_laws_rejected"]
                                        for s in summaries.values())
    output = {
        "schema": 1,
        "claim": "Finite differential agreement on the supplied law corpus; not formal semantic equivalence or a checker soundness proof",
        "case_count": len(cases),
        "expected_true": sum(case["expected_law_truth"] for case in cases.values()),
        "expected_false": sum(not case["expected_law_truth"] for case in cases.values()),
        "corpus_sha256": corpus_hash,
        "checker_source_sha256": reports["shen_host"]["checker_source_sha256"],
        "summary": summaries,
        "cross_backend_mismatch_ids": mismatches,
        "lean_negative_cases_with_setup_or_declaration_errors": bad_lean_negative,
        "shen_rejections_outside_theorem_check": bad_shen_rejections,
        "all_expected": all_expected,
        "report_sha256": {"lean": digest(args.lean), "shen_host": digest(args.host), "shen_native": digest(args.native)},
        "closed_baseline_arithmetic_gaps": [key for key in cases if key.startswith("addition_missing_folding_")
            and all(results[name][key]["accepted"] for name in results)],
    }
    args.out.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({key: output[key] for key in ("case_count", "expected_true", "expected_false", "all_expected")}))
    if not all_expected:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
