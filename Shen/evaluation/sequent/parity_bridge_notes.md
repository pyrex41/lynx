# Original parity: generated conjunction cut

From repository root, using the exact pinned Shen/JIT host executable:

```sh
LYNX_SHEN_HOST=/absolute/path/to/shen-jit/build/shen-jit \
  python3 Shen/evaluation/sequent/parity_bridge_probe.py
```

The script checks the host version against `Shen/toolchains.json`, generates
the ordinary sequent source from the current restricted rule table, and uses
an ephemeral host wrapper and an ephemeral modified return-judgment source.
The wrapper only substitutes the exact `return_judgment.shen` module path
in the standard runner and loads generated code; neither production modules
nor checker caches are copied or edited. It disables the Lynx result cache.

On Shen/JIT 0.13 / kernel 43.7 and OTP 28 the original unchanged SV-COMP
law and certificate pass, the test's actual emitted mutated worker is
rejected and its concrete OTP counterexample holds, and a control that
disables generated `seq.check` makes the original law fail with the original
theorem diagnostic. Thus the real positive derivation actually crosses the
cut. The original predicates, certificate and emitted mutual workers are not
replaced. This is a host run only; no native image was built for this bridge.

The exact cut is **only** `sj.derive-scoped`'s `and-intro` clause. It
checks the original two subproofs against their exact goals with the same
files, allowed calls, refinements, context and scoped facts; only then does
it invoke generated `seq.check` on an abstract conjunction with two opaque
atoms. Each atom is a locally sealed representation of its already-checked
premise, not a certificate-supplied claim. The generated checker validates
conjunction introduction over those two assumptions. No seal persists across
invocations. It is important that the premises are checked *before* the
abstract check and without altered context: the two atom labels alone do not
encode the original propositions or scope.

This is deliberately **not** a general logical adapter: intro and hypothesis,
induction, evaluator and other clauses remain in `sj`. The generated checker
only sees the structural envelope, not the real formula, and its assumptions
are supplied by the adapter. It is not an independent proof of evaluator,
induction, translation, OTP parity, or compiler correctness. The real trust
boundary still includes the temporary source transformation and checked
premises; an unsound `sj`, mapping, generator or runtime invalidates the
result.

Coordination needed with the compiler-interface lane: agree on a generated
checker interface that accepts checker-created, context-bound sealed leaves,
without granting arbitrary certificate-supplied assumptions, and on a stable
encoding of exact `sj` formulas and scoped context. Then replace this
conjunction-only abstraction with a recursive logical translation and test
scope escape, false leaves and swapped/mismatched seals before claiming a
full bridge. The currently available communication surface does not provide
a direct message to the lead; this note is the handoff request.
