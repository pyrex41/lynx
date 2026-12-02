#!/usr/bin/env python3
"""Generate shared leanJ laws for differential evaluation, not a soundness proof."""
import argparse
import copy
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repo / "Shen/tests"))
    from test_kernel import atom, definition, fixture, integer, local, remote, returned, var
    from test_runtime import bind, cons, match, nil
    cases = []

    def add(name, category, body, truth, *, requires=None, proof="(normalize)",
            arity=0, shen_accepts=None, extra=(), lean_proof=None):
        request = fixture(arity, body, requires, extra)
        request["files"][-1]["contents"][0]["proof"]["source"] = proof
        cases.append({"id": name, "category": category, "expected_law_truth": truth,
                      "expected_shen_accepts": truth if shen_accepts is None else shen_accepts,
                      "shen_proof": proof, "lean_proof": lean_proof, "request": request})

    # Exact integers, distinct Unicode atom names, nil and improper lists.
    values = [integer(0), integer(1), integer(2**200 + 123), integer(2**200 + 124),
              atom("\u00c4\u008d"), atom("\u010d"), nil(), cons(integer(1), atom("tail"))]
    for exact in (False, True):
        op = "=:=" if exact else "=="
        for i, left in enumerate(values):
            for j, right in enumerate(values):
                add(f"eq_{'exact' if exact else 'loose'}_{i}_{j}", "ground equality",
                    remote(op, left, right), left == right)
    for i, value in enumerate(values):
        add(f"is_integer_{i}", "ground predicate", remote("is_integer", value),
            value["kind"] == "integer")

    def addition_eq(a, b, c):
        return bind(remote("+", integer(a), integer(b)), "result",
                    remote("==", var("result"), integer(c)))

    for i, (a, b, c) in enumerate([(0, 0, 0), (0, 7, 7), (7, 0, 7),
                                 (0, -7, -7), (-7, 0, -7),
                                 (0, 2**200 + 123, 2**200 + 123),
                                 (2**200 + 123, 0, 2**200 + 123)]):
        add(f"addition_identity_{i}", "integer identity", addition_eq(a, b, c), True)
    for i, (a, b, c) in enumerate([(1, 1, 2), (1, 2, 3), (-1, 1, 0),
                                 (2**200, 2**200, 2**201)]):
        add(f"addition_missing_folding_{i}", "known incompleteness",
            addition_eq(a, b, c), True, shen_accepts=False)
    add("addition_false", "false arithmetic", addition_eq(1, 1, 3), False)

    for i, value in enumerate([integer(0), integer(1), nil(), cons(integer(1), nil()), atom("z")]):
        # Clauses are ordered; each selected case is made true independently.
        patterns = [integer(0), nil(), cons(var("h"), var("t")), var("fallback")]
        selected = [0, 3, 1, 2, 3][i]
        body = match(value, [(p, returned(atom("true" if j == selected else "false")))
                             for j, p in enumerate(patterns)])
        add(f"match_order_{i}", "ordered patterns", body, True)
        wrong = copy.deepcopy(body)
        wrong["cases"][selected]["body"] = returned(atom("false"))
        add(f"match_wrong_{i}", "ordered patterns", wrong, False)

    add("bind_shadow", "lexical binding",
        bind(returned(integer(1)), "x", bind(returned(integer(2)), "x",
             remote("==", var("x"), integer(2)))), True)
    add("direct_call", "translated definitions", local("echo", atom("true")), True,
        extra=[definition("echo", 1, returned(var(0)))])
    direct_defs = cases[-1]["request"]["files"][0]["contents"]
    direct_defs.insert(0, direct_defs.pop())  # Match frontend dependency ordering.
    add("improper_tail", "improper list",
        match(cons(integer(1), atom("tail")), [
            (cons(var("h"), var("t")), remote("==", var("t"), atom("tail")))]), True)
    for i, klass in enumerate(("error", "throw", "exit")):
        raised = {"kind": "raise", "class": klass, "reason": atom("sentinel"), "span": []}
        add(f"raise_ensures_{klass}", "exceptional expectation", raised, False)
        add(f"raise_requires_{klass}", "exceptional precondition", returned(atom("false")),
            True, requires=raised, proof="(vacuous)")
    add("false_requires", "false precondition", returned(atom("false")), True,
        requires=returned(atom("false")), proof="(vacuous)",
        lean_proof='simp [«requires/0»] at requires')
    add("integer_requires_identity", "symbolic integer partition",
        bind(remote("+", integer(0), var()), "answer", remote("==", var("answer"), var())),
        True, requires=remote("is_integer", var()), arity=1,
        proof='(cases-integer "x0" (normalize) (vacuous))')
    add("unrestricted_identity", "symbolic unrestricted term",
        remote("=:=", var(), var()), True, arity=1)
    add("missing_integer_requires", "missing precondition",
        bind(remote("+", integer(0), var()), "answer", remote("==", var("answer"), var())),
        False, arity=1, proof='(cases-integer "x0" (normalize) (vacuous))')
    add("unknown_pattern_no_fallthrough", "symbolic ordered pattern",
        match(var(), [(nil(), returned(atom("false"))), (var("rest"), returned(atom("true")))]),
        False, arity=1)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"schema": 1, "purpose": "shared laws, backend-specific proof certificates",
                                   "case_count": len(cases), "cases": cases}, indent=2, ensure_ascii=True) + "\n")
    print(json.dumps({"path": str(args.out), "cases": len(cases),
                      "true_laws": sum(c["expected_law_truth"] for c in cases),
                      "known_incomplete_true_laws": sum(c["expected_law_truth"] and not c["expected_shen_accepts"] for c in cases)}))


if __name__ == "__main__":
    main()
