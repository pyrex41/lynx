# Ackermann lower-bound certificate

The unchanged law is `m < 2 or ackermann(m, n) >= 2 * n + 3`, under
non-negative integer assumptions. A possible induction invariant avoids
needing an inequality relation between an existential result and a symbolic
affine expression:

```
forall a >= 0, n >= 0,
  exists d >= 0, ackermann(a + 2, n) = 2 * n + 3 + d.
```

Induct on `a`. In the base case, the `ackermann03` result supplies `d = 0`.
For the step, strongly induct on `n` with the outer hypothesis fixed:

* At `n = 0`, apply the outer hypothesis at input `1`; its slack `d` gives
  the new slack `d + 2`.
* For `n > 0`, apply the inner hypothesis at `n - 1`, with slack `d`.
  Its returned value is `2 * n + 1 + d`. Apply the outer hypothesis at
  that non-negative input, obtaining slack `e`. The returned value is
  `4 * n + 5 + 2 * d + e`, hence the new slack is
  `2 * n + 2 + 2 * d + e`, which is non-negative. The recursive step is
  checked with `normalize-return` around `evaluate-known`, because the
  scoped facts are stored in collected normal form.

Finally use `a = m - 2` when `m >= 2`. The original example uses this
certificate under `LYNX_BACKEND=shen`. `ackermann04_generate.py` embeds the checked
`ackermann03` certificate and generates the lower-bound certificate; the
checker validates both nested witnesses and the original law. The final
comparison uses the separate integer-only non-negative-slack rule.

Run the host probe with
`bash ../lynx-shen-team python3 Shen/evaluation/ackermann04_probe.py`.
For native, build the checker with the wrapper and set `LYNX_SHEN_CHECKER` to
its reported path. The probe runs the original and false-mutation checks and
confirms the false case on OTP.
