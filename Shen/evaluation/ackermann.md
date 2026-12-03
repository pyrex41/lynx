# Ackermann Shen prototype

`examples/svbench/recursive/ackermann_shen_probe.exs` isolates the original
`ackermann01_2` function and predicates; it does not yet select Shen for the
complete example or prove its other two laws.

The certificate proves, for every non-negative integer pair, the existence of a
non-negative integer returned by `ackermann`. The outer induction is on `m`;
under its hypothesis, the inner strong induction is on `n`. The nested call
uses the inner hypothesis at `(m, n - 1)` and then the outer hypothesis at
`(m - 1, result)`. Their context records retain different induction kinds and
binders. The proof then specializes this result to the original predicate.

The accompanying calculus draft is intended for review:

* Strong induction validates its predicate with the existing typed scope rather
  than requiring it to be closed. Variables in the surrounding refinements are
  fixed parameters; freshness and capture checks for the induction binder still
  apply, and the hypothesis remains tagged with its own binder and kind.
* The non-negative witness check handles positive constant offsets before
  rejecting the subtraction case. A sum is accepted only when both terms are
  already known non-negative; negative offsets retain their existing bound check.

Run host checks with
`bash ../lynx-shen-team python3 Shen/evaluation/ackermann_probe.py`.
For native checks, build with `Shen/bin/lynx-shen build-checker` in the same
wrapper and set `LYNX_SHEN_CHECKER` to its reported absolute path. The probe
checks acceptance and rejection of a false base case, a nondecreasing inner
induction index, and an induction hypothesis of the wrong kind. It mutates only
the wrapper's disposable container copy.
