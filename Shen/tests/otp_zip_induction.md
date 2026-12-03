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

For the unzip worker, use the return judgment's `induct-list` on the outer
`forall` over pairs, nesting quantifiers for *both* accumulators inside the
induction body. The step can then instantiate the hypothesis with both
consed accumulators. The certificate still needs checked tuple
destructuring, reverse and append identities, and worker return and length
facts; the combined original law has no Shen certificate yet.
