# OTP zip roundtrip: induction requirements

`Lean/LynxTest/ShenOtpZip.lean` checks the original
`examples/otp/lists.exs` `unzip_zip/2` law against the translated OTP 27
(`stdlib` 6.2.2.1) workers captured in
`Lean/LynxTest/Fixtures/ShenOtpZip.lean`. The law quantifies over arbitrary
Erlang terms, requiring both lists to be proper and have equal lengths. It is
not a bounded test. The audit excludes `sorryAx` and nonstandard axioms.
The example itself reports testing OTP 29.1.2; this fixture does not claim that
its generated source is the OTP 29 translation.

The existing `induct-list` and `with-aux` certificate forms suggest the
following **proposed, not implemented** companion syntax:

```lisp
(induct-list-generalizing "xs" ("ys")
  BASE-CERTIFICATE
  (cases-list "ys"
    NIL-CERTIFICATE
    (cons "y" "ys-tail" CONS-CERTIFICATE)))

(induct-list-generalizing "pairs" ("acc-xs" "acc-ys")
  BASE-CERTIFICATE
  (cons "pair" "pairs-tail" STEP-CERTIFICATE))
```

The first form must universally quantify the generalized `ys` in the
induction hypothesis, preserve the equal-length assumption, and make the
`cons`/`nil` branch contradictory. Its simultaneous-cons branch applies the
induction hypothesis to both tails. The second form must generalize *both*
accumulators before induction and permit instantiation with the consed pair
components; treating either accumulator as fixed gives the wrong induction
hypothesis. It also needs checked pair destructuring, list reverse and append
identities, and a way to express the zip/unzip worker results and proper-list
and length facts. These forms are illustrative requirements, not accepted
certificate syntax or evidence that Shen currently proves this law.
