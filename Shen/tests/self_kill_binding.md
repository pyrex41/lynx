# Isolated self-kill binding audit

`LynxTest.ShenSelfKillBinding` compares the complete captured JSON request,
recursively ignoring only fields named `span`. It does not drop proof metadata,
unknown keys, other laws, or table entries. The capture is pinned by the
fixture test. Executable Lean evaluation checks every retained field by
deletion, renaming, and recursive value mutations, and checks span changes.

The experimental selector returns the frozen definitions from
`LynxTest.ShenGeneratedSelfKill`; its kernel-checked theorems transfer the
existing all-runs and bounded-check results to any selected input. This is a
closed whitelist, not a general Core decoder. In particular, the selection
theorem does **not** prove that the captured JSON translates to those Lean
definitions; the rendering provenance and hash test are external checks.
Nor does it prove Shen's JSON parser, normalizer, evaluator, or scheduler
implements the Lean selector. It is not imported by the production checker.

The current Shen reference dispatch cannot directly execute this table:
`st.fun-entry!` in `Shen/shen/terms.shen` accepts only `pure` and `sequential`
entries, whereas both captured entries are `concurrent`. Its binder, target
and direct-call validation ideas may be reusable, but admitting concurrent
entries requires a separate proved account of closure captures, dispatch
depth, process effects, and correspondence with the all-runs scheduler.
The existing spawn-certificate recognizer is also a different, narrowly shaped
proof path; it cannot establish the self-kill law by itself.

The isolated `ShenSelfKillSyntax`, `ShenSelfKillDispatch`, and
`ShenSelfKillReach` Lean audits additionally cover the modeled `exit` and `=:=`
nodes, field-accessor transport, both frozen dispatch entries, guard branch
semantics, and an actual six-step run of the frozen closed program ending in
its synchronous self-exit request. Fixture tests compare the captured guard and
both closure entries with the expected fields. These checks still do not prove
that the production parser or translator creates those Lean definitions, or
that Shen's concurrent evaluator implements the Lean transition system.

`ShenSelfKillReconstruct` adds a typed compositional syntax for the two child
bodies, parent, receive clauses and expectation, plus syntax for the two
dispatch entries. Its interpretation is proved equal to the frozen rendered
program and table; the existing all-runs theorem therefore applies directly
to the reconstructed syntax. A strict field classifier checks the modeled
transported `exit` and guard nodes, and Lean proves mutations to
`exit_signal` and `==` are rejected.

This is still not end-to-end JSON reconstruction: only those two call nodes are
classified; the surrounding syntax and entries are fixed Lean definitions,
and their higher-order continuations are Lean functions. The captured-node
checks are executable provenance checks, not a kernel-verified JSON parser.
Shen's native evaluator, dispatcher, concurrent scheduler and checker are
separate correspondence obligations. No production checker imports this audit.

`ShenSelfKillComplete` adds a pure, deliberately exact shape checker over the
**entire** modeled transport value, including both closures and all other
captured files and options. Lean proves that any accepted value is equal to the
whole span-free snapshot, so every differing modeled field is rejected. It also
proves projections of the accepted value recover both modeled calls and the
full two closure entries, and that successful selection of the typed
reconstruction has the all-runs property. The snapshot itself is reified from
the captured fixture at elaboration time; JSON byte parsing, span normalization
and reification are not kernel-verified by this theorem. Object ordering and
integer lexemes in the modeled transport are checked exactly.

This is an exact-shape selector, not a general semantic Core decoder: its
typed program is selected for that one complete shape, rather than recursively
translated from every Core node. A future native implementation needs a
separate proof that its parser and checker accept exactly the same modeled
values and that its evaluator, dispatch and all-runs search correspond. Until
then the complete modeled proof does not authorize production admission.

The complete audit also defines an exact checker over the structural encoded
`Wire` term. Lean proves it agrees with checking the decoded modeled `Value`
when string encoding round-trips, and that successful modeled wire selection
implies the reconstructed all-runs law. This is a term projection boundary,
not a verified parser for JSON or Shen source text.

For an executable cross-check, `Shen/scripts/emit_self_kill_transport.lean`
prints the Lean-reified snapshot as inert Shen data. Set
`LYNX_SELF_KILL_MODELED_TRANSPORT` to that output and run
`Shen/tests/test_self_kill_exact_transport.py` against the pinned Shen host.
The test compares the emitted text with the existing Python transport encoder,
then uses the isolated `self_kill_exact_probe.shen` comparator on the original,
span-only changes, and mutations of the exit, guard, closures, expectation and
unknown fields. Duplicate JSON keys are rejected by the Python parser. These
are executable parity checks: the Lean printer, Python parser/normalizer,
Shen reader and native equality operation are not yet mechanically connected
to the modeled term theorem. The probe is not loaded by the production checker.

`ShenSelfKillCandidate` and `self_kill_candidate_probe.shen` model an isolated
candidate dispatch for the **one** `self_kill_is_final` all-runs certificate.
The Lean model proves that every selected modeled shape has the all-runs
property and rejects witness mode and extra certificates. The no-Lean
`test_self_kill_candidate.py` exercises the native probe and mutations.

This is not a shipped verdict: the captured request contains four laws, and
the runner requires a verified verdict to cover all four. Its proof source is
also the capture placeholder `(capture-only)`; the experiment supplies its
marker as a separate candidate certificate. The native probe takes its snapshot
as an argument, so an untrusted caller can supply a matching mutated snapshot;
the negative-boundary test demonstrates this deliberately. A real adapter
would need a generated, trusted snapshot, proof-source binding, exact complete
law coverage and a proved native-to-Lean correspondence. The probe is not
imported by the shipped checker and must not return or be treated as `verified`.
