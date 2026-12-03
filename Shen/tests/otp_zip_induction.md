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

The symbolic `lists:reverse/2` primitive now consumes an already checked,
exactly matching recursive return fact after unfolding a cons. Its accumulator
must match the consed head, and the initial call is not replaced by a fact.
`test_return_judgment.py` checks these restrictions; this is an inference
building block, not a proof of either original roundtrip law.

`test_otp_unzip_worker.py` checks symbolic base and cons equations against
`fixtures/otp29_unzip_workers.json`, captured from OTP 29.1.2 / stdlib 8.1.1.
The accumulator variables and return values remain arbitrary; swapped
components are rejected. These are conditional equations using hypotheses for
recursive calls and reverse, not an induction certificate or the complete
accumulator invariant.

`Shen/scripts/capture_otp_zip_original.exs` selects only the original zip
group, explicitly sets the Shen backend, and replaces only Lean proof bodies
with a deliberately invalid capture placeholder. On the pinned host and native
checker this captures both original theorem definitions, but verification
rejects the first one as expected. It is not a positive law verification or
a meaningful false-law mutation test.
