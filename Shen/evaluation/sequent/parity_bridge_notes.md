# Original parity: recursive generated logical bridge

## Production versus bridge timing

Run the probe with `--benchmark-rounds 7`, and repeat with `--native` for
the isolated native images. It warms both variants once, alternates their
order, disables the result cache, and reports each sample and the median.
Both variants exercise the same original law and certificate; the mutation
workload also checks the concrete OTP counterexample and rejection by Lynx.
Timings include a fresh Mix process, translation, and verification. Native
build time is outside the measurement.

On pinned Shen/JIT 0.13 with OTP 29.1.2 / Elixir 1.20.4:

| Verifier | Original law (ms) | Original + false mutation (ms) |
| --- | ---: | ---: |
| Production host | 808.5 | 1247.0 |
| Bridge host | 823.7 | 1274.6 |
| Production native | 599.3 | 843.0 |
| Bridge native | 603.1 | 832.2 |

These end-to-end samples show no clear speed advantage for this fragment.
The host bridge also loads generated code on startup. Both native variants
and the disabled-checker control satisfy the eval-free manifest checks.

## Bridge controls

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

For the pinned Linux toolchain, first commit these scratch files (the wrapper
exports tracked files), then run explicitly from the isolated worktree:

```sh
bash /private/var/folders/nh/ncg8xhd91h925n5nzgysjs6c0000gn/T/opencode/lynx-shen-team \
  python3 Shen/evaluation/sequent/parity_bridge_probe.py --native
```

Native mode exports only explicitly enumerated tracked inputs and the runner's
module list to a temporary directory. It appends the generated bridge to the
scratch return judgment so the native runner hashes the actual source. It
builds using the normal `runner.py build-checker` and the pinned Yggdrasil,
checks `needs-eval=false` and `cannot-reach=eval`, then runs the original and
mutation with `LYNX_SHEN_CHECKER` pointing to the built image. Finally it
builds a separate image from a separately hashed disabled bridge and requires
the original theorem to be rejected. No original tracked source or existing
cache is overwritten.

The wrapper run passed on OTP 29: the native image accepted the original,
the mutation test confirmed rejection, and the separately built disabled image
rejected the original with the expected theorem diagnostic. Both manifests
reported `needs-eval=false` and `cannot-reach=eval`.
