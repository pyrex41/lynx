#!/usr/bin/env python3
"""Check shared leanJ law bodies with ordinary Lean proof payloads only."""
from __future__ import annotations
import copy
import argparse
import hashlib
import json
from pathlib import Path
from protocol import LeanRunner, accepted

HERE = Path(__file__).resolve().parent
CORPUS = HERE.parent / "corpus/cases.json"


def proof_for(case):
    if case.get("lean_proof"):
        return case["lean_proof"]
    if case["id"] == "integer_requires_identity":
        return ('cases x0 <;> simp [«requires/1», «ensures/1», '
                'Erlang.erlang.«is_integer/1», Erlang.erlang.«+/2», '
                'Erlang.erlang.«==/2»] at requires ⊢')
    if case["id"] == "unrestricted_identity":
        return 'simp [«ensures/1», Erlang.erlang.«=:=/2»]'
    if case["id"] == "missing_integer_requires":
        return ('cases x0 <;> simp [«ensures/1», Erlang.erlang.«+/2», '
                'Erlang.erlang.«==/2»]')
    if case["id"] == "unknown_pattern_no_fallthrough":
        return 'cases x0 <;> simp [«ensures/1»]'
    theorem = case["request"]["files"][-1]["contents"][0]
    return "first | rfl | cases requires" if "requires" in theorem else "rfl"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus', type=Path, default=CORPUS)
    parser.add_argument('--out', type=Path, default=HERE / 'corpus-results.json')
    args = parser.parse_args()
    cases = json.loads(args.corpus.read_text())["cases"]
    results = []
    with LeanRunner() as runner:
        for index, case in enumerate(cases):
            request = copy.deepcopy(case["request"])
            proof = proof_for(case)
            for file in request["files"]:
                for decl in file["contents"]:
                    if decl["kind"] == "theorem":
                        decl["proof"]["source"] = proof
            result = runner.request(request)
            result.update(id=case["id"], category=case["category"],
                          expected_law_truth=case["expected_law_truth"],
                          accepted=accepted(result), proof=proof)
            result["matched_expected_truth"] = result["accepted"] == case["expected_law_truth"]
            results.append(result)
            args.out.write_text(json.dumps({
                "complete": len(results) == len(cases), "case_count": len(cases),
                "checked": len(results), "results": results,
                "corpus_sha256": hashlib.sha256(args.corpus.read_bytes()).hexdigest(),
            }, ensure_ascii=False, indent=2) + "\n")
            if index % 20 == 0 or not result["matched_expected_truth"]:
                print(json.dumps({"index": index + 1, "id": case["id"],
                                  "accepted": result["accepted"],
                                  "expected": case["expected_law_truth"]}), flush=True)
    print(json.dumps({"checked": len(results), "accepted": sum(r["accepted"] for r in results),
                      "matched_expected_truth": sum(r["matched_expected_truth"] for r in results)}), flush=True)


if __name__ == "__main__":
    main()
