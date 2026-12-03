# Fresh original single-law capture

`self_kill_single_request.json` comes from the pinned OTP 29 toolchain by
running `Shen/scripts/capture_self_kill_single.exs`. The script reads the
existing `examples/concurrency/self_kill.exs`, retains only the first law,
selects `backend: :shen`, and substitutes the explicit inert proof payload
`(self-kill-all-runs 2 64)` for its Lean proof. The original function
definitions, law name and `expects: self_kill() == :ok` are unchanged. The
shipped checker rejects this experiment as `unsupported spawn/send program`.

The captured request has one law, three source definitions and one closure.
`generate_self_kill_single.py` verifies the source Core definitions and closure
against the prior original capture and generates the fixture and the isolated
`self_kill_single_generated.shen` probe. The Lean single-law audit also
kernel-checks equality of the modeled source definitions against that capture,
checks the payload and one-entry table, and directly proves the all-runs
property with depth 2 and fuel 64.

The probe embeds its snapshot; it does not take one from a caller. It returns
only `candidate-only`, never `verified`, and is not loaded by the production
checker. The capture's JSON parser, normalization, native generated text,
certificate parsing, and native scheduler are still not mechanically related
to the Lean model. Core-to-rendered-Lean correspondence is also not established
by the snapshot checks; do not interpret this experiment as admission.

The generated candidate now decodes its input and embedded snapshot with
`lj.decode-json` and calls `scx.source-compare`. The isolated
`ShenSelfKillSourceCompare` audit checks the exact helper source against the
public Shen syntax model and proves its evaluation compares the entire modeled
`SValue`, with structural equality supplied as an external callback. Acceptance
implies equality of every deterministic projection and, under explicit
transport-decoding hypotheses, equality of the two modeled decoded values.
It also pairs that result with the independent all-runs theorem.

This does not yet prove the whole native selector: the generated wrapper's
certificate patterns and embedded snapshot are not source-audited, and the
native byte decoder and equality primitive have not been proved to implement
their modeled counterparts. Equality of the `toSValue` projections is not yet
proved injective back to the incoming wire or JSON bytes. The source model is
parameterized by a Boolean equality callback; the implication from acceptance
to identical values assumes that callback is sound. It is not itself an
executable native checker.
