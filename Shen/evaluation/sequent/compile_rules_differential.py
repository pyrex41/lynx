#!/usr/bin/env python3
"""Emit a finite closed-judgment differential against judgments.shen.

Load judgments.shen and the generated rules first, then this program.
This enumerates concrete examples, not a parity proof.
"""
from itertools import product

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

print("(include [seq.judgments])")
print("""(define seqgen.compare
  Goal Proof ->
    (let Host (seq.check Proof Goal)
         Generated (seqgen.check [] Goal Proof)
      (if (= Host Generated)
          Host
          (simple-error (make-string "differential mismatch: ~S ~S" Goal Proof)))))""")
print("(set seqgen.successes 0)")
for goal, proof in product(goals, proofs):
    print(f"(if (seqgen.compare {goal} {proof}) "
          "(set seqgen.successes (+ 1 (value seqgen.successes))) false)")
print(f'(output "differential: {len(goals) * len(proofs)} pairs, ~A successes~%" '
      "(value seqgen.successes))")
