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
`self_kill_single_generated.shen` snapshot and
`self_kill_single_wrapper.shen` probe. Load both, snapshot first. The Lean single-law audit also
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

This does not yet prove the whole native selector: the embedded snapshot has
not been linked to its Lean model by a kernel-checked source decoder, and the
native byte decoder and equality primitive have not been proved to implement
their modeled counterparts. Equality of the `toSValue` projections is not yet
proved injective back to the incoming wire or JSON bytes. The source model is
parameterized by a Boolean equality callback; the implication from acceptance
to identical values assumes that callback is sound. It is not itself an
executable native checker.

## Runnable source-text audit

From the repository root, run:

```sh
python3 -m unittest discover -s Shen/tests -p test_self_kill_single.py -v
```

This checks the entire generated wrapper text (including its exact selector and
fallback) and the embedded snapshot against the normalized fixture transport.
It also checks rejection of duplicate object keys and trailing JSON data by the
Python reader. Without `LYNX_SHEN_HOST`, the native selector tests are skipped.
With Lean installed, the additional cross-check against the reconstructed Lean
snapshot can be run from the repository root as follows:

```sh
cd Lean
lake build LynxTest.ShenSelfKillSourceCompare
lake env lean --run ../Shen/scripts/emit_self_kill_transport.lean --single > /tmp/lynx-self-kill-single.transport
cd ..
LYNX_SELF_KILL_MODELED_TRANSPORT=/tmp/lynx-self-kill-single.transport python3 -m unittest discover -s Shen/tests -p test_self_kill_single.py -v
```

The emitter and byte comparison are executable cross-checks, not a kernel
proof of the emitter, parser, selector or source-to-model correspondence.
Supplying `LYNX_SHEN_HOST` additionally exercises the selector on the pinned
Shen/JIT and its mutations. A complete admission argument still needs a
mechanically checked parser and selector, linkage of the actual embedded
snapshot to the reconstructed Core program and its all-runs theorem, and
soundness of the native decoding and equality implementations. No production
admission follows from this audit.

`LynxTest.ShenSelfKillWrapper` additionally checks the complete generated
candidate-wrapper file's token stream directly against a syntax model and
interprets its ordered clauses. The generator emits the wrapper separately from
the large snapshot so this check need not normalize the entire snapshot.
Its selected-branch theorem composes with the comparator theorem and the
independently reconstructed all-runs result. Run
`lake build LynxTest.ShenSelfKillWrapper` in `Lean/`; the module audits its
transitive axioms. This link still assumes callbacks for snapshot retrieval,
JSON decoding and equality/comparator execution. It does not prove that the
native Shen reader or runtime implements the syntax model, nor that the decoded
native snapshot is the reconstructed one.

`LynxTest.ShenSelfKillDecoder` isolates the remaining decoder boundary in
`NativeDecoderAgrees`. It proves that successful translation from modeled
decoded values to proper-list `SValue`s is injective. Under this per-input and
per-snapshot decoder relation, the byte round trip, exact snapshot argument,
and the existing comparator soundness assumptions, wrapper acceptance implies
both equality of the full modeled normalized request with the captured
snapshot and equality of their encoded wires. Run
`lake build LynxTest.ShenSelfKillDecoder` in `Lean/`; its module audits the
axioms. Its concrete Lean UTF-8 corollary discharges the byte round-trip using
`utf8_roundtrip`, but does not equate Lean's conversion with the native one.
This does not establish native JSON reading, normalization, wire
argument construction, native UTF-8/scalar decoding, or native equality.

`LynxTest.ShenCodecDecoder` checks the complete final `lj.decode-json`
procedure's token stream against `Shen/shen/codec.shen`, and proves that its
ordered selector chooses the `[jb Bytes]` branch. Under explicit callbacks
for successful UTF-8 validation and byte-to-string conversion, that branch
agrees with a modeled `ReplayTransport` byte leaf. A `ja`-headed list also
selects the recursive clause and constructs its result, assuming the two
recursive calls return the supplied head and proper-list tail. Run
`lake build LynxTest.ShenCodecDecoder` in `Lean/` for the kernel check and
axiom audit. The recursive correspondence theorem composes those clauses
for structural wires under the reader, clause-execution, and UTF-8 contracts.

`LynxTest.ShenSelfKillReader` constructs the exact modeled reader value
for the normalized single-law snapshot and proves that it satisfies
`ReadsWire`. Its decoder corollary requires agreement with that concrete
value rather than an independent structural reader hypothesis. The
`test_inert_reader_matches_raw_embedded_snapshot` probe runs `sd.read` on
the runner's parenthesized transport and compares the raw result with the
embedded snapshot before decoding; a changed version field must differ.
It passed on both pinned Shen/JIT hosts and in an isolated Yggdrasil slice
with `needs-eval=false`. These are executable checks of reader agreement;
the native reader's execution is still an assumption of the Lean corollary.

The pinned-reader source audit checks the SHA-256 of Shen/JIT's generated
`stage0/reader.forms` and locates the selected list actions in
`shen.<s-exprs>`, `shen.cons-form`, and `shen.add-sexpr`. Both pinned
toolchains contain the same generated file. Lean checks the captured action
text and proves that its modeled list actions produce the exact request
value and the constructor tree for the embedded snapshot. The decoder
corollaries derive `ReadsWire` from those results. This covers the actions
after lexical recognition; the connection from native parser execution to
those actions, and from native constructor evaluation to the Lean judgment,
remains an assumption.

The audit now also checks the generated reader's delimiter byte tests
(`40`, `41`, `91`, `93`). Lean checks delimiter recognition over the
modeled token stream, the pinned list actions, and execution of the
resulting `cons` tree. Both modeled inputs yield the same wire; malformed
delimiters and multiple top-level forms are rejected by the model.
The kernel now checks the full lexing equations for the bracket literal
and its parenthesized request spelling. The byte chunks come from the
generated snapshot definition, and the source test checks the
parenthesized bytes against the normalized runner input. The checked
append law shows that processing the input in chunks preserves lexing.
`byte_reader_decoder_agrees` uses these equations directly. Native
execution correspondence remains a separate premise.

`test_native_reader_and_compiled_snapshot` builds the isolated reader
probe with pinned Yggdrasil. It checks that the emitted KLambda body of
`scx.single-snapshot` is exactly the expected `cons` tree and that the
slice cannot reach `eval`. It then runs the native binary on the exact
parenthesized request and bracket literal, with a changed-version control.
The Lean theorem `compiled_snapshot_decoder_agrees` derives the snapshot
decoder premise from the compiled-body equation and constructor execution
with the `cons` primitive contract. The executable probe provides concrete
evidence for these boundaries; it does not prove correspondence for native
parser execution, compilation, or the native primitive itself.

The request-side probe checks the raw `shen.<s-exprs>` pair (empty
remainder and singleton output) before `compile` and `sd.one` select its
components. The source audit checks the pinned `compile` definition.
Lean's `exact_request_parse_result` proves the same pair for a restricted
token parser, and `exact_request_compile_result` derives the singleton
output. The byte-branch model separately scans parentheses, whitespace,
lowercase symbols, and unsigned integers using the reader's digit ranges
and Horner step. It keeps source offsets so a remainder is a suffix of
the original bytes. Lean checks the exact byte scan against the token
stream and proves that erasing offsets commutes with sequence parsing.
`exact_request_byte_parse` gives the empty byte remainder and singleton
wire, and `request_driver_decoder_agrees` now uses that byte model through
`compile`, `sd.read`, and `sd.one`. The native probe also checks a nonempty
remainder containing a closing parenthesis and trailing space. The source
audit and probe provide evidence for the pinned implementation.

`Lean/LynxTest/ShenReaderKLambda.lean` interprets the generated
`shen.<s-exprs>` dispatcher from `pinned_reader_sequence.kl.txt`. The source
audit compares the entire definition byte for byte on both pins. The
dispatcher proof uses the token-level semantics of its primitive calls;
`exact_pinned_sequence_refines` starts from the checked byte scanner and
proves that the interpreted dispatcher and the byte parser both return
the empty remainder and singleton wire. `exact_pinned_sequence_compile`
then extracts the singleton. The same evaluator loads the pinned helper
bodies for delimiter checks, recursive sequence wrappers, YACC pair
construction and projections, failure and empty parses, comment and
whitespace dispatch, atom dispatch, and `shen.add-sexpr`. The source
audit checks all 44 helper bodies byte for byte on both pins. Lean checks
that the exact token stream contains no `$` symbol and carries that fact
through each recursive parse. The generated `shen.add-sexpr` guard
therefore returns false at every parenthesis action, and evaluation takes
its `cons` branch. The interpreter also executes the generated symbol and
unsigned-integer recognizers, including digit collection and Horner
accumulation. `exact_request_leaf_recognized` checks every atom in the
exact request on its canonical spelling followed by a transport separator.
The theorem quantifies over all bytes after the separator and proves that
the entire suffix, starting with that separator, is left unread.
`exact_pinned_request_execution` composes these atom calls over the
original bytes with the generated token dispatcher and the checked byte
parser. `exact_pinned_byte_sequence` goes through the generated sequence
body with byte input: an atom call evaluates its generated recognizer on
the current byte suffix, and each recursive sequence call receives the
bytes returned by the preceding helper. The resulting execution relation
returns an empty byte remainder and the singleton wire. Whitespace
skipping and the failure of comment and quoted-string recognition on
this input use restricted primitive models. Native execution remains a
separate obligation.

`exact_pinned_byte_compile` interprets the pinned `compile` definition
from `pinned_reader_compile.kl.txt`. The body calls the checked byte
sequence parser, evaluates the generated failure and residue predicates,
and projects the output with `shen.<-out>`. The result is the singleton
form that the `sd.one` model selects. The focused probe checks the exact
unprocessed read and verifies that a nonempty remainder raises on both
pins, including in the eval-free native slice. The Lean wrapper model
only checks whether a parse returns a value; it does not model the
exception text or the residue write.

`exact_pinned_unprocessed_reader` interprets the generated
`read-from-string-unprocessed` definition and its grammar lambda,
composing the checked `compile` and byte sequence execution. The
source audit checks this definition byte for byte on both pins.
`exact_pinned_reader_decoder` additionally supplies the singleton
selection and structural decoder premise. The generated
`shen.str->bytes` and `shen-jit.buffer->list` bodies are now interpreted:
the buffer traversal proof covers all lengths, including zero, and
establishes that descending byte reads and prepending reconstruct the
UTF-8 buffer in order. The reader execution consumes that conversion
result. Native string-buffer allocation and indexed access are modeled
primitives; the codec callback contracts and native execution
correspondence remain assumptions.

The scoped decoder theorem only requires validity and conversion for
byte leaves of the actual wire. Lean verifies that every byte leaf of
the exact self-kill snapshot is ASCII, so the empty-list and ASCII-step
contracts of `lj.utf8?` suffice. `ShenCodecBytes.lean` checks the
`lj.bytes-string` source and proves by induction that its recursive
conversion preserves the complete raw byte list under the `n->string`
and `cn` primitive contracts. `exact_pinned_reader_raw_codec` composes
these results. The native primitive contracts, recursive clause
execution, and interpretation of the resulting raw string still
require native correspondence.
The host and eval-free native probes separately check that `jfalse 127`
and `127) jb` preserve the complete suffix after the first atom.
