# Original parity: recursive generated logical bridge

Base `d5589c5`, with compiler-interface commit `f66c2da` cherry-picked
(local equivalent `b030727`). From the repository root:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit/build/shen-jit \
  python3 Shen/evaluation/sequent/parity_bridge_probe.py
```

The script validates the host version against `Shen/toolchains.json`, generates
the compiler's rule table, and wraps the exact standard host invocation. It
uses an ephemeral modified copy of the return judgment and a generated file,
without changing production sources, copying checker caches, or enabling the
Lynx result cache. It modifies only the generated scratch output to thread
checker parameters and add the scoped callback rule; there is no runtime eval.

On Shen/JIT 0.13 / kernel 43.7 and OTP 28, the unchanged original parity law
and certificate pass. The test compiles the mutated emitted worker, confirms
its concrete OTP counterexample, and confirms the original law is rejected.
Disabling generated checking makes the original law fail with the theorem
diagnostic. Direct negative checks reject a missing hypothesis, altered
context, altered goal, and a possible opaque/compound collision. These runs
exercise the original predicates and mutual workers, not substitutes.

## Boundary and trust

The scratch `sj.derive-scoped` clauses for hypothesis, implication intro and
conjunction intro call `sb.check`. `sb.proof` recursively translates their
proofs into generated `hyp`, `there`, `intro`, and `both`. `sb.formula`
preserves `implies` and `and` structurally; every other full original
proposition is wrapped as `[opaque Original]`. This is an injective structural
embedding, not a constant tautology or a hash. Original context order is
preserved and hypotheses are selected by exact original proposition equality.

At any other proof node, the adapter embeds `[sealed Context Goal Proof]` in
the generated derivation. Its scratch generated callback compares the current
encoded goal and entire ordered context to the encodings of the leaf's exact
original goal and context, then invokes `sj.derive-scoped` on that exact
original leaf, with the same files, allowed calls, refinements and scoped
facts. A certificate cannot introduce a sealed node directly through
`sb.proof`: non-logical syntax is wrapped and checked by `sj`. For intros
and conjunctions inside the fallback, `sj` re-enters the adapter. The raw
leaf carries no independent authority; the ordinary `sj` check is mandatory.

The sequent implementation, its parameter-threading transformation, encoding,
scoping checks, `sj` evaluator and induction rules, frontend/worker emission,
and Shen/JIT remain trusted. There is no soundness metatheorem. In particular
the direct adversarial tests do not prove correctness of all encodings or
fallback rules. This is an experiment, not a production checker interface.

Native build was not attempted: the available `/Users/reuben/projects/yggdrasil`
is at `d83f591`, not the pinned `32bb216`, and does not contain the required
`builders/jit/build.sh`; no pinned local builder was found. A native run needs
the pinned checkout and a scratch image containing the modified judgment plus
generated code, with the usual `needs-eval=false` and `cannot-reach=eval` checks.
