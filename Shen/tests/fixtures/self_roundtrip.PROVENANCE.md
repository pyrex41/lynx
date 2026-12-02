This fixture was translated from `self_roundtrip.erl` with Elixir 1.19.2 and
OTP 28 (ERTS 16.1.1), using Lynx's Core-to-JSON translator and Lean runner.
It is a closed diagnostic program, not a proof law. The generated Lean source
is `Lean/LynxTest/Fixtures/SelfRoundtrip.lean`.

SHA-256:

- Erlang: `8374ee1d335bd384ebedb5ca831efb811d368adb3199c9e2078642fe61e25d9d`
- JSON: `5059b011237d59fc8d8719c40a1a70b17627ea68a9613ff9567b5819a47c32c2`
- Lean: `f53e46787b1e47e9403b63397cf1b760ca81ece6b1e6b395f656cd3272c15c92`

Regenerate from the repository root using that toolchain:

```
MIX_ENV=test mix run Shen/scripts/capture_self_roundtrip.exs
```

The diagnostic probe explores the literal receive program without issuing a proof
verdict. Its regression checks the returned atom, a cutoff, a mismatched receive
that deadlocks, and rejection of fabricated literal-pattern binders. The
finite oracle audit compares reachable states and transitions from this
translated input with the Lean reference machine.

The Lean grammar representation is handwritten and checked against the
generated artifact by a checked equality proof. The receive-scheduler proof
relates source and reference steps within the corresponding one-message phase.
Exhaustiveness of startup, the JSON decoder, and Shen executable refinement
remain separate proof obligations.
