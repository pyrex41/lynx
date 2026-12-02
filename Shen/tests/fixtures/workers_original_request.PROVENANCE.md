The diagnostic fixture was extracted from the existing
`examples/concurrency/workers.exs` source at Lynx commit
`e950bc25c1b5cce502c747791a3258ed5422f385`. Its SHA-256 was
`dfc7b8b9a221490ca9bbc74084f8f7e1699c4f88e3d4ea5b6cc6aff0c753f7a5`.
The fixture SHA-256 is
`62679d605968b8c76bbf2bc4053f130e2f37bf4ad6b7cc4df8403583d0b6b378`.

The capture ran with Elixir 1.18.4 and OTP 27.3.4.1 (ERTS 15.2.7).
It compiles the original module and original `sum_workers_is_three:ensures`
helper, retaining the generated function table; only the unused proof payload
is replaced with `(normalize)`.

From the repository root, regenerate with the pinned Elixir/OTP toolchain:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run Shen/scripts/capture_workers_probe.exs /tmp/workers.json
cmp /tmp/workers.json Shen/tests/fixtures/workers_original_request.json
```

Explore using the Shen/JIT 0.13 host pinned by `Shen/toolchains.json`:

```sh
LYNX_SHEN_HOST=/path/to/shen-jit python3 Shen/scripts/concurrent_probe.py \
  Shen/tests/fixtures/workers_original_request.json \
  --module Elixir.WorkersProofsTest --law sum_workers_is_three --fuel 32
```

This diagnostic adapter and machine are not part of the proof kernel. The
result always has `accepted: false`; cutoffs, deadlocks and unsupported
operations are reported separately.
