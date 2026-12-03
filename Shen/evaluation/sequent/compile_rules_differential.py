#!/usr/bin/env python3
"""Emit a finite closed-judgment differential against judgments.shen.

Load judgments.shen and the generated rules first, then this program.
This enumerates concrete examples, not a parity proof.
"""
import argparse
from itertools import product

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--generated-host", action="store_true",
                    help="compare the generated datatype instead of judgments.shen")
args = parser.parse_args()

atoms = ["1", "2"]
goals = atoms + [f"[{op} {a} {b}]" for op, a, b in
                 product(("implies", "and"), atoms, atoms)]
goals += ["[implies 1 [implies 2 1]]",
          "[implies 1 [implies 2 [and 1 2]]]",
          "[implies 1 [and 1 1]]"]
proofs = ["hyp"]
proofs += [f"[{tag} hyp]" for tag in ("there", "intro")]
proofs += [f"[intro [{tag} hyp]]" for tag in ("there", "intro")]
proofs += [f"[both {a} {b}]" for a, b in product(
    ("hyp", "[there hyp]", "[intro hyp]"), repeat=2)]
proofs += ["[intro [both hyp hyp]]",
           "[intro [intro [there hyp]]]",
           "[intro [intro [both [there hyp] hyp]]]",
           "[intro [intro [both hyp [there hyp]]]]"]

print("(include [seqgenhost.judgments])" if args.generated_host else "(include [seq.judgments])")
host = "(seqgenhost.check [] Goal Proof)" if args.generated_host else "(seq.check Proof Goal)"
print("""(define seqgen.compare
  Goal Proof ->
    (let Host HOST_CALL
         Generated (seqgen.check [] Goal Proof)
      (if (= Host Generated)
          Host
          (simple-error (make-string "differential mismatch: ~S ~S" Goal Proof)))))""".replace("HOST_CALL", host))
print("(set seqgen.successes 0)")
for goal, proof in product(goals, proofs):
    print(f"(if (seqgen.compare {goal} {proof}) "
          "(set seqgen.successes (+ 1 (value seqgen.successes))) false)")
print(f'(output "differential: {len(goals) * len(proofs)} pairs, ~A successes~%" '
      "(value seqgen.successes))")
if args.generated_host:
    contexts = [
        ("[]", "1", "hyp"),
        ("[2 1]", "1", "hyp"),
        ("[2 1]", "1", "[there hyp]"),
        ("[1]", "2", "hyp"),
        ("[1]", "[implies 2 1]", "[intro [there hyp]]"),
        ("[1]", "[and 1 2]", "[both hyp hyp]"),
        ("[[implies 1 2]]", "[implies 1 2]", "hyp"),
        ("[[and 1 2] 1]", "1", "[there hyp]"),
        ("[1 | bogus]", "1", "hyp"),
    ]
    print("""(define seqgen.compare-context
  Context Goal Proof ->
    (if (= (seqgenhost.check Context Goal Proof) (seqgen.check Context Goal Proof))
        true
        (simple-error "context differential mismatch")))""")
    for context, goal, proof in contexts:
        print(f"(seqgen.compare-context {context} {goal} {proof})")
    print(f'(output "context differential: {len(contexts)} cases~%")')
