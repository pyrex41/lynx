#!/usr/bin/env python3
"""Compile a deliberately small sequent-rule language to ordinary Shen.

Derivations are hyp, [there Proof], [intro Proof], and [both Left Right].
Formulae are integers, [implies Formula Formula], [and Formula Formula].
The generated checker takes an explicit list of formulae, a goal and a proof.
The compiler is an experimental untrusted frontend, not a soundness proof.
"""
import argparse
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


def compile_datatype(rules):
    """Emit the same table as host datatype rules, after ordinary validation.

    Load the ordinary output first. Use only in a trusted, fresh Shen image:
    shen.typecheck consults ambient rules in addition to this datatype.
    """
    compile_rules(rules)
    declarations, certificate_clauses = [], []
    for rule in rules:
        proofs, guard = rule["proofs"], rule["guard"]

        def term(value):
            if isinstance(value, str):
                return value[1:] if value.startswith("$") else value
            return "(" + " ".join(term(part) for part in value) + ")"

        goal = term(rule["goal"])
        names = set(re.findall(r"\b[A-Z][A-Za-z0-9]*\b", goal))
        names.update(p[1:] for p in proofs)
        ignored = "SeqgenIgnored"
        while ignored in names or ignored == "Context":
            ignored += "X"
        if guard is None:
            whole_context = "Context"
        elif guard == ["nonempty"]:
            whole_context = f"[{ignored} | Context]"
        else:
            whole_context = f"[{term(guard[1])} | Context]"

        premise_lines = []
        for context, target, proof in rule["premises"]:
            if context == "same":
                ctx = whole_context
            elif context == "tail":
                ctx = "Context"
            else:
                ctx = f"[{term(context[1])} | {whole_context}]"
            premise_lines.append(f"  {term(proof)} : (seqgenhost.proves {ctx} {term(target)});")
        constructor = ("(" + " ".join([rule["tag"]] + [term(p) for p in proofs]) + ")"
                       if proofs else rule["tag"])
        declarations.append("\n".join(premise_lines + [
            "  ________________________________________",
            f"  {constructor} : (seqgenhost.proves {whole_context} {goal});"]))

        pattern = ("[" + " ".join([rule["tag"]] + [term(p) for p in proofs]) + "]"
                   if proofs else rule["tag"])
        body = "true"
        for proof in reversed(proofs):
            body = f"(and (seqgenhost.certificate {term(proof)}) {body})"
        certificate_clauses.append(f"  {pattern} -> {body}")
    return """\\\\ Generated host datatype; load only in a trusted Shen image.
(datatype seqgenhost.judgments
""" + "\n\n".join(declarations) + """)

(define seqgenhost.certificate
""" + "\n".join(certificate_clauses) + """
  _ -> false)

\\\\ Typechecker types represent lists as nested cons terms, not data lists.
(define seqgenhost.context-type
  [] -> []
  [A | Rest] -> (cons cons (cons A (cons (seqgenhost.context-type Rest) []))))

\\\\ seqgen.formula and seqgen.context come from the ordinary output.
(define seqgenhost.check
  Context Goal Proof ->
    (and (seqgen.context Context)
      (and (seqgen.formula Goal)
        (and (seqgenhost.certificate Proof)
          (let Type (cons seqgenhost.proves (cons (seqgenhost.context-type Context) [Goal]))
            (= (shen.typecheck Proof Type) Type))))))
"""


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--datatype", action="store_true", help="emit host datatype instead")
        parser.add_argument("table", nargs="?", help="JSON rule table (default: built-in table)")
        args = parser.parse_args()
        if args.table:
            with open(args.table, encoding="utf-8") as source:
                table = json.load(source)
        else:
            table = RULES
        sys.stdout.write(compile_datatype(table) if args.datatype else compile_rules(table))
    except (ValueError, OSError, json.JSONDecodeError) as error:
        print(f"rule compiler: {error}", file=sys.stderr)
        sys.exit(1)
