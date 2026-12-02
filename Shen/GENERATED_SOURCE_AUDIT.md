# Generated single-root source audit

`GeneratedShenSyntax` models the restricted pattern matching and proper-list
construction and append used by the four original generated rule files. `GeneratedShenSource`
kernel-checks that the token streams in those files match the modeled trees.
`GeneratedShenTyped` proves their modeled results agree with the generated typed
self, send, handle and return plans for every environment, queue, mailbox and code payload in
the specified forms. The code encoding is a parameter, not a Core translation
proof.

Run `PATH="$HOME/.elan/bin:$PATH" python3 Shen/tests/audit_generated_source.py`
from the repository root. The audit invokes Lean directly on all nine source modules,
then kernel-checks a batch of theorems that each mutated rule fails the
source identity check. This
fresh invocation matters: Lake does not track `include_str` inputs and a cached
build alone can overlook a changed Shen file. Run the generator's `--check` as
well to verify deterministic artifact freshness.

The send model matches caller and literal destination PIDs against zero and
appends to the existing queue; mismatching either PID is proved to reject.

The handle model removes the head signal, appends its message to the mailbox,
and emits no transition for an empty queue. The receiver and signal-source
PIDs are both constrained to zero.

The receive rule and its select, keep and transition helpers are checked as
four separate loaded files. A bounded first-order clause interpreter proves
that the recursive scan selects the first matching atom, keeps skipped messages
in order, binds the result and agrees with the typed transition (or waits).
The equality model is scoped to the generated atom-pattern comparison.

The source-checked `crg.steps` dispatcher calls the five rule bodies in their
actual order. Its bounded interpretation is proved equal to the encoded typed
step list for every live state in the literal-code fragment, including states
with both an instruction and a queued signal enabled. This is a model of the
source language, not an executable Shen or reader refinement proof.

A typed `sourceReplay` model consults that source-gated dispatcher at every
choice; a checked positional relation identifies the selected encoded branch
with the typed transition, and replay equivalence transports a successful
witness to the existing Lynx reachability theorem. Its event comparison uses
typed choices; it does not interpret the externally loaded `cr.replay` driver
or prove its event parser correct.

The loaded `crg.pick` body is source-checked and interpreted for all natural
indices and lists, including missing and unsupported indices. Installing this
source model discharges the successful portable-index pick callback contract.

The loaded `crg.decision` body is source-checked, and its bounded interpreter
is proved equal to the shared typed decision for all 32 Boolean inputs.
Installing that model discharges the successful-step and terminal decision
callback contracts while preserving the source-pick callback.

The loaded decrement and atom-goal helpers are also source-checked. Their
bounded interpretations discharge recursive fuel decrement and terminal goal
comparison for typed inputs; nonpositive decrement and unequal goals are
covered. The stacked helper models preserve the decision and pick callbacks.

The ten loaded `cr.replay` driver and routing definitions have checked source
identity and a bounded clause interpreter, including repeated-variable event
matching. For the portable event grammar, encoded equality is proved exactly
equivalent to typed event equality, including for a selected source-dispatch
branch. Kernel lemmas cover individual routing, fuel, wrong-event, terminal
and recursive-decrement behavior. A kernel-checked induction relates a complete finite driver witness to
`sourceReplay` and to actual Lynx reachability, provided explicit contracts for
step decoding, the generated decision/pick/decrement helpers, and terminal
atom checking hold. The dispatcher callback is required to agree with the
source-gated dispatcher; indexed choice correspondence is proved. These
callback contracts and the Shen reader/JIT remain proof obligations, so the
induction does not justify executable admission. A further composition installs
the source-linked decision, pick, decrement and atom-goal models automatically;
its typed witness only assumes step decoding and agreement of the external
root-dispatch callback with the checked dispatcher. For canonical ordered
step objects, `ClosedObjectWitness` also installs the checked field, step and
dispatcher models and proves a forward witness result without callback
assumptions. `canonical_driver_sound` now also proves the reverse direction:
given a literal-code source state, canonical ordered step objects indexed by
`Fin 2`, portable typed events, and the modeled driver witness at interpreter
fuel `12 * trace.length + 20`, it constructs a typed witness without assuming
any selected transition. `canonical_driver_replay` and
`canonical_driver_reaches` transport that result to typed replay and the
established single-root Lynx program. Replay depth is an independent input.
`decoded_driver_sound` extends this to arbitrary lists of decoded transport
objects when each object's checked source decoder returns a portable index and
event; it existentially recovers the typed trace instead of assuming choices.
The source decoder is proved to accept either ordering of the two portable
fields. The index inversion theorem checks arbitrary input to the modeled
source index decoder. Its selected source clause can emit a successful result
only for index 0 or 1. The event and combined step results still need the
corresponding inversion proofs before the replay theorem can infer the
portable-decoding premise from successful replay. Production admission also
requires connecting the interpreter to the executable verifier.

The actual step, event, index and step-values source definitions are checked
byte-for-byte against modeled clauses, including quoted literals. The bounded
interpreter decodes every supported typed event and index and proves a complete
step result under explicit `sd.fields?` and `sd.get` callback contracts. A
false field-check result is proved to reject before lookup; rejection of
duplicate and extra fields by the actual field helper is only tested so far.
`TransportWitness` installs that decoder model and carries the resulting trace
through driver replay to typed replay and Lynx reachability. The object helper source is modeled: `sd.get` and `sd.fields?` are proved for
arbitrary well-shaped string-key entry lists. The field theorem checks allowed
membership and rejects duplicates; canonical two-field validation (both
orders) plus specific duplicate, extra and non-string rejection cases are
checked.
`ObjectWitness` removes field and step callback assumptions for canonical
ordered objects. Malformed entry-shape coverage beyond the checked cases, JSON-byte parsing,
and the Shen reader/JIT remain unproved boundaries.

The rules execute only in the diagnostic replay path. The model does not prove
Shen's reader, pattern matcher, runtime, code loading, or JIT implements this
semantics; the other generated rules and Core decoding remain separate proof
obligations. No theorem acceptance is enabled by this audit.
