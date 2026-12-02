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

The diagnostic probe rejects the literal receive pattern; its regression adds
protocol metadata around the original translated definition and confirms
`accepted: false`. The Lean grammar representation is handwritten and checked
against this artifact by an independent equality proof, not a verified JSON
decoder. The selector and root-prefix lemmas are partial refinement facts, not
a scheduler simulation between the generated Result and the reference code.
