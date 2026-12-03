#!/usr/bin/env python3
"""Compile a deliberately small sequent-rule language to ordinary Shen.

Derivations are hyp, [there Proof], [intro Proof], and [both Left Right].
Formulae are integers, [implies Formula Formula], [and Formula Formula].
The generated checker takes an explicit list of formulae, a goal and a proof.
The compiler is an experimental untrusted frontend, not a soundness proof.
"""
import json
import re
import sys


RULES = [
    {"tag": "hyp", "goal": "$G", "proofs": [],
     "guard": ["head-is", "$G"], "premises": []},
    {"tag": "there", "goal": "$G", "proofs": ["$P"],
     "guard": ["nonempty"], "premises": [["tail", "$G", "$P"]]},
    {"tag": "intro", "goal": ["implies", "$A", "$B"], "proofs": ["$P"],
     "guard": None, "premises": [[["extend", "$A"], "$B", "$P"]]},
    {"tag": "both", "goal": ["and", "$A", "$B"], "proofs": ["$L", "$R"],
     "guard": None, "premises": [["same", "$A", "$L"], ["same", "$B", "$R"]]},
]

VAR = re.compile(r"\$[A-Z][A-Za-z0-9]*\Z")
TAG = re.compile(r"[a-z][a-z0-9-]*\Z")


def compile_rules(rules):
    """Validate the whole table before producing any output; raise ValueError."""
    if not isinstance(rules, list) or not rules:
        raise ValueError("expected a nonempty rule table")
    clauses, tags = [], set()
    for rule in rules:
        if not isinstance(rule, dict) or set(rule) != {
            "tag", "goal", "proofs", "guard", "premises"
        }:
            raise ValueError("invalid rule fields")
        tag, goal, proofs = rule["tag"], rule["goal"], rule["proofs"]
        if not isinstance(tag, str) or not TAG.fullmatch(tag) or tag in tags:
            raise ValueError("invalid or duplicate tag")
        tags.add(tag)
        bound = set()

        def variable(x):
            return (isinstance(x, str) and VAR.fullmatch(x) is not None
                    and x != "$Context")

        def pattern(x):
            if variable(x):
                if x in bound:
                    raise ValueError("duplicate pattern variable")
                bound.add(x)
                return x[1:]
            if isinstance(x, list) and len(x) == 3 and x[0] in ("implies", "and"):
                return "[" + x[0] + " " + pattern(x[1]) + " " + pattern(x[2]) + "]"
            raise ValueError("invalid goal pattern")

        goal_code = pattern(goal)
        if not isinstance(proofs, list):
            raise ValueError("invalid proofs")
        for p in proofs:
            if not variable(p) or p in bound:
                raise ValueError("invalid or duplicate proof variable")
            bound.add(p)
        proof_set = set(proofs)
        formula_set = bound - proof_set

        def formula_ref(x):
            if not isinstance(x, str) or x not in formula_set:
                raise ValueError("unbound formula variable")
            return x[1:]

        checks = []
        guard = rule["guard"]
        if guard is not None:
            if guard == ["nonempty"]:
                checks.append("(cons? Context)")
            elif isinstance(guard, list) and len(guard) == 2 and guard[0] == "head-is":
                checks.append(f"(and (cons? Context) (= (hd Context) {formula_ref(guard[1])}))")
            else:
                raise ValueError("invalid guard")
        premises = rule["premises"]
        if not isinstance(premises, list):
            raise ValueError("invalid premises")
        used = []
        for premise in premises:
            if not isinstance(premise, list) or len(premise) != 3:
                raise ValueError("invalid premise")
            context, target, proof = premise
            if context == "same":
                ctx = "Context"
            elif context == "tail" and guard == ["nonempty"]:
                ctx = "(tl Context)"
            elif isinstance(context, list) and len(context) == 2 and context[0] == "extend":
                ctx = f"[{formula_ref(context[1])} | Context]"
            else:
                raise ValueError("invalid context")
            if not isinstance(proof, str) or proof not in proof_set:
                raise ValueError("unbound proof variable")
            used.append(proof)
            checks.append(f"(seqgen.derives {ctx} {formula_ref(target)} {proof[1:]})")
        if sorted(used) != sorted(proofs):
            raise ValueError("each proof variable must be used exactly once")
        body = "true"
        for check in reversed(checks):
            body = f"(and {check} {body})"
        cert = "[" + " ".join([tag] + [p[1:] for p in proofs]) + "]" if proofs else tag
        clauses.append(f"  Context {goal_code} {cert} -> {body}")
    return """\\\\ Generated from a validated restricted rule table; no eval.
(define seqgen.formula
  [implies A B] -> (and (seqgen.formula A) (seqgen.formula B))
  [and A B] -> (and (seqgen.formula A) (seqgen.formula B))
  N -> (integer? N))

(define seqgen.context
  [] -> true
  [A | Rest] -> (and (seqgen.formula A) (seqgen.context Rest))
  _ -> false)

(define seqgen.derives
""" + "\n".join(clauses) + """
  _ _ _ -> false)

(define seqgen.check
  Context Goal Proof ->
    (and (seqgen.context Context)
         (and (seqgen.formula Goal) (seqgen.derives Context Goal Proof))))
"""


if __name__ == "__main__":
    try:
        table = json.load(open(sys.argv[1], encoding="utf-8")) if len(sys.argv) == 2 else RULES
        if len(sys.argv) > 2:
            raise ValueError("usage: compile_rules.py [table.json]")
        sys.stdout.write(compile_rules(table))
    except (ValueError, OSError, json.JSONDecodeError) as error:
        print(f"rule compiler: {error}", file=sys.stderr)
        sys.exit(1)
