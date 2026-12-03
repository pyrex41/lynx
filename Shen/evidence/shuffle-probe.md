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

The live request can also be checked directly against the actual translated
OTP 29 `rand:shuffle_r/4`:

```
bash ../lynx-shen-team python3 Shen/scripts/inspect_shuffle_returns.py /tmp/shuffle-live-debug
```

The return judgment proves the nil and singleton branches for all symbolic
bitstream and state values. A changed-state conclusion is rejected, as is
substitution of the distinct `dummy_seed` dispatcher identity for
`dummy_next`; retaining the original identity is accepted. This uses the
host checker on the original translation, not the complete original law or
its native checker. The main law remains blocked by symbolic `seed_s` before
the relevant branch is reached. `shuffle_short_probe.shen` records an
incomplete case split and is expected to fail.
