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

## Shared replay-control decision tree

The shared JSON specification also contains a first-order decision tree over
five normalized Boolean inputs: whether the trace is empty, fuel is positive,
the step is valid, a transition was found, and its event matches. Its leaves
are terminal, fuel rejection, invalid-step rejection, transition mismatch, and
continue. `Lynx.Shen.ReplayDecision` defines the tree and its Lean interpreter;
the generator emits the Lean tree, corresponding nested Shen decisions, and a
natural-number predecessor operation. The diagnostic Shen replay calls the
generated decision at the initial, step-validation, and transition-selection
stages, and uses the generated predecessor before recursion.

`generated_decision_eq` checks all Boolean combinations against the intended
control behavior, and the portable check's success branch calls the generated
Lean decision and predecessor before recurring. Its existing all-state
`check_eq` and reachability theorems still hold. A kernel test shows that
changing an invalid-step leaf to continue violates the desired decision. The
independent pinned executable test checks all 32 Boolean combinations and four
predecessor values, and the 225-case full replay differential remains in place.
Generator tests check that a decision-tree mutation changes both targets and
that unknown predicates are rejected; `--check` and `--check-shen` detect stale
outputs. The Lean source evaluates the generated tree rather than a second
handwritten decision function.

The spec-to-Shen generator and execution of its output are still not proved
semantics-preserving. Its Boolean inputs are supplied by handwritten Shen
adapters, and the source checker, certificate decoder, JSON transport,
`cc.steps`, and recursive transition-state correspondence remain outside this
shared first-order decision proof. The Lean recursion's rejection paths still
use the established source-shaped definitions; the theorem checks the shared
tree separately for all input combinations. This is not a general-purpose Shen
interpreter or an acceptance rule.

## Generated single-root transition rules

The shared specification now also contains an ordered first-order root-rule
program: self, literal self-send, literal-atom receive, literal-atom return,
and FIFO handle. The generator emits the Lean `rootRules` value and Shen
`crg.root-*` implementations with `crg.steps`. The diagnostic witness replay
uses `crg.steps` in place of `cc.steps`. This generated machine is deliberately
restricted to one root and the literal grammar emitted by the narrow decoder;
it is not a replacement for the broad concurrency explorer.

`RootStepSpec` is a finite typed rule language whose Lean interpreter dispatches
to the established source-model operations. `canonical_eq` proves its ordered
rule program equals `SingleRootSourceModel.sourceSteps` on every admitted live
state; stopped states have no transitions. `GeneratedRootReplay.replay_eq`
proves equality of generated-rule and earlier source-model replay for all
fuels and traces, while preserving the literal-program invariant, and its
`replay_reaches` theorem transports a terminal replay to actual Lynx
reachability. A fixture theorem replays the portable witness and proves the
captured generated function's outcome. A kernel test shows moving handle ahead
of receive changes the order when both are enabled.

The pinned executable audit compares generated Shen, the separate `cc.steps`
implementation, and both Lean models on 29 states and 24 ordered branches,
including simultaneous receive/handle and skipped messages. The 225-case
portable replay differential also passes. Generation freshness checks cover the
rule program and both generated targets; a mutation test swaps rule order and
requires both targets to change. `sd.decode`, initial-state construction, JSON
transport and decision-input adapters remain separate dependencies. The rule
names and ordering are shared data, but the non-send Shen rule bodies and send instruction-pattern wrapper
are handwritten and not proved to implement the Lean rule interpreter. A
source-language semantics or verified code generator is still needed before
trusting actual Shen execution or enabling theorem acceptance.

## Shared typed send transformation

The send rule's event and next-state expressions now come from the shared
`send_transform` tree rather than a handwritten Shen rule body. The plan
specifies the source/target IDs, a typed environment expression, and a typed
queue expression. The latter two can refer to their input or recursively bind
the message / append a message. The generator validates the expression sorts
and emits both a Lean `SendRuleSpec.Plan` and the corresponding Shen send body.
The outer Shen instruction pattern and the other scheduler rule bodies remain
fixed templates.

The Lean interpreter evaluates the generated plan. `generated_send_eq`
proves its event, lexical binding, queue and continuation equal the source
model's send step for every scoped input; the root-rule interpreter now uses
that plan directly. Its existing ordered-step, replay equivalence and actual
Lynx reachability proofs continue to hold. Kernel-checked mutation examples
show that omitting the queue append or changing the target violates the
required step. Generator tests also mutate binding, queue and target, require
both target files to change, and reject an ill-typed expression. Freshness is
checked by `generate_single_root_replay_ops.py --check` or `--check-shen` in a
Shen-only export.

The pinned differential still compares generated Shen, the independent
`cc.steps` and both Lean models on 29 states / 24 ordered branches; the 225-case
portable replay comparison also passes. This is not a proof that the Python
generator preserves the AST semantics in Shen, or that Shen execution implements
the emitted source. Event/input encoding, instruction-pattern recognition,
JSON decoding, non-send rule bodies, and the broader scheduler remain explicit
trust boundaries. No theorem acceptance is enabled.
