# Generated self, send, handle and return source audit

`GeneratedShenSyntax` models the restricted pattern matching and proper-list
construction and append used by the four actual generated rule files. `GeneratedShenSource`
kernel-checks that the token streams in those files match the modeled trees.
`GeneratedShenTyped` proves their modeled results agree with the generated typed
self, send, handle and return plans for every environment, queue, mailbox and code payload in
the specified forms. The code encoding is a parameter, not a Core translation
proof.

Run `PATH="$HOME/.elan/bin:$PATH" python3 Shen/tests/audit_generated_source.py`
from the repository root. The audit invokes Lean directly on the source module,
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

The rules execute only in the diagnostic replay path. The model does not prove
Shen's reader, pattern matcher, runtime, code loading, or JIT implements this
semantics; the other generated rules and Core decoding remain separate proof
obligations. No theorem acceptance is enabled by this audit.
