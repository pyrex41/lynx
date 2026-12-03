# Native sequent experiment: `svbench_even_odd`

## Finding

`proofs/svbench_even_odd.sexp` is a 674-line, 34,183-byte proof tree. It is a
good stress fixture for sequent representation, but not a small proof: most of
the file is repeated case analysis over conjunctions and implications. The
current checked-certificate entry point is `sk.verify` →
`sk.verify-ensures` → `sk.verify-laws` → `sk.rule`. For ordinary pure laws,
`sk.rule` selects `sk.pure-rule` → `sj.check-context` → `sj.derive-scoped`.
For apply-map laws, `sk.rule` selects `sk.apply-rule`; its `apply-map-list`
branch also calls `sj.check-context` → `sj.derive-scoped` (kernel.shen:450).
Thus the return-fact judgment is already reachable; no bridge is needed.

`sj.check-context` is the candidate native-sequent boundary. It receives
validated files, kernel-computed allowed propositions, refinements, scoped
context, goal, and proof. Keep callers responsible for constructing those
trusted inputs; replace/wrap the proof representation below this boundary
rather than bypassing it.

## What would move into native sequents

The proof tree's logical syntax is the candidate type-level replacement:

- Propositions: `returns`, `implies`, `and`, `forall-integer`,
  `forall-nonnegative-integer`.
- Structural/inference steps: `hypothesis`, `intro`, `apply`, `and-intro`,
  `and-left`, `and-right`, `vacuous`, universal introduction/elimination,
  and induction-hypothesis use.
- This fixture's domain splits: integer bound and parity cases.
- Operational leaves: `evaluate`, `evaluate-with`.
- Proof plumbing: `with-aux`, nested `with-fact`-style context management.

The native types should replace parsing/shape validation of those proof
constructors and their recursive admissibility checks, not the source
evaluator. In particular, `returns` propositions refer to actual compiled
definitions and Erlang `rem`; `evaluate`/`evaluate-with` need checked facts
from that program. Existing relevant evaluator operations include call
resolution and evaluation (`sr.eval-call-with-facts`, budget 1000), integer
normalization/status/comparison (`sn.*`, `sr.integer-status`,
`sr.bounded-integer-equality`), and scoped variable/value validation
(`sj.valid-value-in-scope?`, `sj.integer-witness?`). Those remain semantic
trusted infrastructure unless independently proved/refined; a native proof
type does not make evaluator answers true.

## Overlap and trust boundary

The overlap is the proof vocabulary and scoped-context discipline: the
sexp's conjunction, implication, quantifier, case, and induction proof steps
correspond closely to rules already represented in `sj.derive-scoped`.
The checked path is `sk.rule` → `sk.pure-rule`/`sk.apply-rule` →
`sj.check-context` → `sj.derive-scoped`. Preserve this boundary:

1. Native constructors cannot be forged through unchecked decoding, `eval`,
   user-defined datatype rules, supplied axioms, or a successful comparison
   of suspended work.
2. Every elimination/induction rule checks exact goal substitution, freshness,
   and witness/refinement side conditions.
3. Evaluator leaves are generated/validated against the original theorem's
   module, helpers, and arguments; the certificate cannot provide return facts.
4. False properties must fail; unsupported or exhausted evaluation blocks
   rather than becoming a premise.

## Smallest useful slice

Start with a positive theorem `P -> P` over a `returns ... true` proposition:
one implication introduction, one hypothesis, no evaluator leaf. Add a
negative mutation that changes the consequent and confirm rejection. This
isolates native proposition/context typing and the bridge to `sk.rule` from
integer arithmetic.

Then use the smallest real slice of this fixture: the top-level
`forall-integer`/`cases-integer-bound` plus one `returns` fact discharged by
evaluation and the other branch by `vacuous`. This tests a genuine universal
law and a real operational leaf without adopting the 674-line parity induction.
For a first realistic positive/false pair, use the existing simpler
`proofs/svbench_addition.sexp` if its matching request is available; otherwise
extract a theorem branch from `svbench_even_odd` without weakening its claim.
Do not treat a branch artifact as proof of the full even/odd theorem.

## Integration contract and savings estimate

Contract: replace or wrap the proof argument at `sj.check-context` with
restricted native sequent constructors; validate against the goal and scope
built by `sk.pure-rule`/`sk.apply-rule`; return only a checked result through
that existing call. Retain the current evaluator for program-return leaves,
reject unsupported constructors, and preserve exact theorem coverage and
kernel trust checks. Run the positive and mutated-false pair through the
shipped native checker, not merely the host Shen/JIT.

Measured scope: the fixture itself is 34 KB/674 lines, with repeated
conjunctive branch scaffolding (117 `returns`, 48 `implies`, 21 `and`, 20
`and-intro`, 25 `and-left`/`and-right`, and 10 each of `apply` and
`evaluate`). The judgment implementation is 45.5 KB/838 lines. These are
upper-bound surfaces, not projected savings: a native representation can
remove S-expression construction/dispatch and possibly simplify proof-rule
matching, but evaluator/refinement logic remains. No credible code-savings
number can be inferred without a prototype; report the exact removed Shen
clauses and added native declarations after the slice lands, and count shared
support only once.
