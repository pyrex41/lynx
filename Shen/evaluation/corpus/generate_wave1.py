#!/usr/bin/env python3
"""Focused exact-map, guard, and signed-arithmetic differential cases."""
import argparse
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    sys.path.insert(0, str(args.repo / "Shen/tests"))
    from test_kernel import atom, fixture, integer, remote, returned, var

    def mp(*pairs):
        return {"kind": "map", "entries": [
            {"key": key, "value": value, "span": []} for key, value in pairs], "span": []}

    cases = []

    def add(case_id, category, body, truth=True, arity=0, proof="(normalize)", lean=None):
        request = fixture(arity, body)
        request["files"][0]["imports"].append("Erlang.maps")
        request["files"][-1]["contents"][0]["proof"]["source"] = proof
        cases.append({"id": case_id, "category": category,
                      "expected_law_truth": truth, "expected_shen_accepts": truth,
                      "shen_proof": proof, "lean_proof": lean, "request": request})

    def map_call(name, *args):
        return remote(name, *args, module="Erlang.maps")

    def equal(computation, expected):
        return {"kind": "bind", "computation": computation, "vars": [var("answer")],
                "body": remote("=:=", var("answer"), expected), "span": []}

    keyed = mp((integer(1), atom("integer")), (atom("1"), atom("atom")))
    add("map_integer_atom_keys_distinct", "exact map key identity",
        equal(map_call("get", atom("1"), keyed), atom("atom")))
    add("map_integer_key_not_atom_key", "exact map key identity",
        equal(map_call("get", integer(1), keyed), atom("integer")))
    add("map_put_replaces_exact_key", "exact map update",
        {"kind": "bind", "computation": map_call("put", integer(1), atom("new"), keyed),
         "vars": [var("updated")], "body": equal(map_call("get", integer(1), var("updated")), atom("new")), "span": []})
    add("map_put_preserves_other_key", "exact map update",
        {"kind": "bind", "computation": map_call("put", integer(1), atom("new"), keyed),
         "vars": [var("updated")], "body": equal(map_call("get", atom("1"), var("updated")), atom("atom")), "span": []})

    # Guards are tested with ordered clauses: a false guard must allow the
    # fallback clause, while a true guard must retain its pattern binding.
    def guarded(value, guard, guarded_body, fallback):
        return {"kind": "match", "expressions": [value], "span": [], "cases": [
            {"patterns": [var("bound")], "guard": guard, "body": returned(guarded_body), "span": []},
            {"patterns": [var("other")], "body": returned(fallback), "span": []}]}

    add("guard_true_keeps_binding", "guarded clauses",
        equal(guarded(integer(4), remote("is_integer", var("bound")), var("bound"), integer(0)), integer(4)))
    add("guard_false_falls_through", "guarded clauses",
        equal(guarded(atom("x"), remote("is_integer", var("bound")), integer(1), integer(2)), integer(2)))
    add("guard_false_body_not_selected", "guarded clauses",
        equal(guarded(atom("x"), remote("is_integer", var("bound")), atom("selected"), atom("fallback")), atom("selected")),
        False)
    add("guard_symbolic_predicate_not_assumed_false", "symbolic guard conservatism",
        equal(guarded(var(), remote("is_integer", var("bound")), atom("selected"), atom("fallback")), atom("fallback")),
        False, arity=1,
        lean='cases x0 <;> simp [«ensures/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«=:=/2»]')
    add("map_symbolic_put_does_not_preserve_known_key", "symbolic map conservatism",
        {"kind": "bind", "computation": map_call("put", var(), integer(9), mp((integer(1), integer(2)))),
         "vars": [var("updated")], "body": equal(map_call("get", integer(1), var("updated")), integer(2)), "span": []},
        False, arity=1,
        lean='cases x0 <;> simp [«ensures/1», Erlang.maps.«put/3», Erlang.maps.«get/2», Erlang.erlang.«=:=/2»]')

    # Erlang div truncates toward zero; rem has the dividend's sign.
    for x, y in [(-7, 3), (7, -3), (-7, -3), (-1, 2), (1, -2),
                 (-(2**200 + 5), 7), ((2**200 + 5), -7)]:
        quotient = (abs(x) // abs(y)) * (-1 if (x < 0) != (y < 0) else 1)
        remainder = x - quotient * y
        for op, expected in (("div", quotient), ("rem", remainder)):
            add(f"signed_{op}_{'neg' if x < 0 else 'pos'}_{'neg' if y < 0 else 'pos'}_{abs(x)}_{abs(y)}",
                "signed integer arithmetic", equal(remote(op, integer(x), integer(y)), integer(expected)))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"schema": 1, "purpose": "focused differential boundary coverage",
                                    "case_count": len(cases), "cases": cases}, indent=2) + "\n")
    print(json.dumps({"cases": len(cases), "true": sum(c["expected_law_truth"] for c in cases),
                      "false": sum(not c["expected_law_truth"] for c in cases)}))


if __name__ == "__main__":
    main()
