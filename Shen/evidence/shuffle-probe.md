# OTP 29 shuffle capture

`Shen/scripts/verify_shuffle_probe.exs` runs the live backend on the
translated original short-list law and its OTP dependencies. Its placeholder
certificate is useful for capturing the original dispatch and apply expressions.

```
bash ../lynx-shen-team mix run Shen/scripts/verify_shuffle_probe.exs \
  Shen/proofs/shuffle_short_probe.shen /tmp/shuffle-live-debug
```

The live path validates the OTP 29 translation and rejects the placeholder
certificate at the original short-list theorem. Running the original example
directly does not exercise Shen: its unchanged laws explicitly select Lean,
and the container reported that `lake` was unavailable.

`apply-returns` and `with-scoped-aux` have positive and false-target mutation
tests on a separate dispatcher program. These tests do not establish either
shuffle law. The eventual-depth return and dispatcher-dependent obligations
for the original program remain open.
