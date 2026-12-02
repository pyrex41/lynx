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

## Shared first-order operations

`Shen/spec/single_root_replay_ops.json` is the shared declarative specification
for the bounded branch-selection table and terminal atom string comparison.
`generate_single_root_replay_ops.py` deterministically emits both the Shen
operations in `single_root_replay_generated.shen` and Lean operations in
`SingleRootReplayGenerated.lean`. The diagnostic replay invokes the generated
Shen operations; the kernel-checked portable model invokes the generated Lean
operations. `generated_pick_eq` proves the generated Lean table is exactly
list indexing for indices below two and rejects all others;
`generated_atomGoal_eq` proves the Lean comparator is string equality. The
existing all-state `check_eq` and reachability theorems remain proved with
these operations. A changed table that does not implement the required index
mapping causes the Lean theorem to fail.

Run `python3 Shen/scripts/generate_single_root_replay_ops.py --check` to compare
both committed outputs byte-for-byte with regeneration. A Shen-only export can
run `--check-shen`, which verifies the Shen output without needing the Lean
file. Generator tests also verify that changing the shared table changes both
outputs and that duplicate branch indices are rejected. The pinned 225-case
cross-executable audit above ran with the generated Shen operations.

The generator is a small program with fixed target templates; its output is not
a formally verified compiler or a checked Shen interpreter. The proofs check
the generated Lean operations, and regeneration checks freshness, but neither
establishes that the emitted Shen source has those semantics on every input.
The Shen reader and runtime, JSON transport, remaining replay recursion,
`sd.decode`, and `cc.steps` remain separate proof obligations. In particular,
checking a hash or byte-for-byte regeneration detects stale artifacts but is
not an operational-semantics theorem. Certificate acceptance remains disabled.
