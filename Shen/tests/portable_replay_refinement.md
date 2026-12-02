# Portable replay correspondence

`Lynx.Shen.SingleRootPortableReplay.check` is an independently structured,
source-shaped Lean transcription of the root-only `cr` replay logic. It checks
allowed event shapes, branch indices 0 or 1, fuel before each step, exact
selected event, and a stopped atom goal. The kernel-checked theorem `check_eq`
shows that it equals `valid choices && SingleRootReplay.accepts` for every
Lean state, trace, fuel and atom goal. `check_reaches` transports a successful
check to the actual `Lynx.reachable` statement through the previously proved
source-model and translated-Result simulations. The real fixture has a separate
kernel-checked theorem, and all 32 binary branch-index assignments for its
five fixed events are reduced in the kernel: exactly one succeeds.

The executable Shen and Lean implementations were compared on 45 portable
traces at each of fuel 0, 1, 4, 5 and 6. The corpus includes all 32 binary
index assignments for the fixed fixture trace, each truncation, event
mutations, wrong goals and an extra terminal step. The pinned Linux x86-64
Shen/JIT 0.13 run matched all 225 results, including exactly two positive
witnesses at fuel 5 and 6. This is a finite audit, not an exhaustive proof of
Shen execution or JSON parsing. The test-only Lean JSON reader also is not a
verified correspondence to Shen's JSON reader.

From the repository root:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit LYNX_LAKE=/absolute/path/to/lake \
  python3 Shen/tests/audit_portable_replay.py
```

The test used `lynx-baseline-pinned:local` and Shen/JIT from
`/tmp/lynx-baseline-022a770/Shen/.tools/shen-jit/build/shen-jit`; a Docker
host wrapper must map the checkout to `/work` and forward arguments. The
standalone replay itself remains Shen-only and always reports `accepted:false`.

## Candidate shared specification and freshness boundary

The small first-order logic for event-tag and root-ID validation, index range,
branch selection, bounded recursion, event equality, and final atom-goal
comparison could be described in a shared typed AST. One generator could emit
Lean definitions and the Shen `cr.event`, `cr.index`, `cr.pick`, `cr.replay`,
`cr.next`, `cr.selected` and `cr.finished` clauses from that AST. The existing
`sd.decode` and `cc.steps` are external inputs to that logic; generating the
replay fragment alone would not verify them.

A useful checked extraction would define an interpreter for the AST in Lean,
prove its correspondence with `SingleRootReplay.accepts`, and verify that a
parser of the generated restricted Shen syntax yields the same AST. A separate
operational-semantics theorem would still be required to relate executing that
Shen syntax and `cc.steps` to the Lean AST; merely generating both files is not
such a theorem. The generator, target parser, representation of strings and
integers, and Shen runtime must be included in the trust analysis.

Freshness could be checked by deterministic regeneration in CI, comparing the
committed Lean and Shen outputs byte-for-byte with generated outputs and binding
the specification and generator revisions by digest. A hash alone detects
changes but does not prove semantic equivalence. If a generated file differs,
the proof and audit must be rebuilt; no acceptance path should use a stale
artifact. This design is a next step, not a claim that the current handwritten
source has been generated or formally extracted.
