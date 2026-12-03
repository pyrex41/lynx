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
