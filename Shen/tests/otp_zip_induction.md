# OTP zip roundtrip: induction requirements

`Lean/LynxTest/ShenOtpZip.lean` checks the original
`examples/otp/lists.exs` `unzip_zip/2` law against the translated OTP 27
(`stdlib` 6.2.2.1) workers captured in
`Lean/LynxTest/Fixtures/ShenOtpZip.lean`. The law quantifies over arbitrary
Erlang terms, requiring both lists to be proper and have equal lengths. It is
not a bounded test. The audit excludes `sorryAx` and nonstandard axioms.
The example itself reports testing OTP 29.1.2; this fixture does not claim that
its generated source is the OTP 29 translation.

The checker now accepts `induct-paired-list` for two distinct theorem
parameters. It checks all constructor cases and supplies the conditional
induction hypothesis only in the cons/cons case, at the two exact tails.
`Shen/tests/test_paired_induction.py` checks the premise and tail scopes.

Induction that generalizes arbitrary accumulators still needs a proof form.
One possible syntax is:

```lisp
(induct-list-generalizing "pairs" ("acc-xs" "acc-ys")
  BASE-CERTIFICATE
  (cons "pair" "pairs-tail" STEP-CERTIFICATE))
```

This form must generalize *both* accumulators before induction and permit
instantiation with the consed pair
components; treating either accumulator as fixed gives the wrong induction
hypothesis. It also needs checked pair destructuring, list reverse and append
identities, and a way to express the zip/unzip worker results and proper-list
and length facts. These forms are illustrative requirements, not accepted
certificate syntax or evidence that Shen currently proves this law.
