# Original subtraction-based gcd01_1

`Shen/proofs/svbench_gcd01.sexp` proves the first unchanged law in
`examples/svbench/recursive/gcd.exs`. Regenerate it with
`python3 Shen/proofs/elaborate_gcd01.py > Shen/proofs/svbench_gcd01.sexp`.
The probe installs the certificate with `backend: :shen`, removes only the
Lean termination suffixes, and isolates this law from the other gcd laws.

This source's `gcd` does **not** recurse on a remainder: it returns zero for
nonpositive arguments, returns either argument when they are equal, and
otherwise subtracts the smaller positive argument from the larger. A
quotient/remainder witness would not describe those recursive calls.

For positive integer arguments the auxiliary proves an exact return
`gcd(a, b) = r + 1` for some nonnegative integer `r`. The new positive-pair
induction rule is justified by the natural measure `a + b`; each permitted
induction instance replaces precisely the larger positive argument by its
difference with the smaller. Integer trichotomy supplies the exact strict
comparison or equality used by each branch. The proof obtains a checked
recursive return before evaluating the original call. For nonpositive inputs
it evaluates the original call directly; it does not short-circuit the law
before the call.

The shared checker additions are the scoped pair-induction rule, checked
integer trichotomy, and typed relational comparison/equality facts. Tests
cover rejected out-of-scope, non-decreasing, nonpositive, untyped, and
capture-prone instances. The probe first requires the unchanged law to pass,
then confirms with OTP that changing `gcd(m, n) >= 1` to `>= 2` is false at
`(1, 1)` and requires the checker to reject that mutation.

```sh
bash ../lynx-shen-team python3 Shen/evaluation/gcd01_original_probe.py \
  --certificate Shen/proofs/svbench_gcd01.sexp
bash ../lynx-shen-team Shen/bin/lynx-shen build-checker
bash ../lynx-shen-team python3 Shen/evaluation/gcd01_original_probe.py \
  --certificate Shen/proofs/svbench_gcd01.sexp \
  --checker /tmp/teams-shen-resume-mccarthy/Shen/build/checker/lynx-shen-checker
```

The native checker path depends on the worktree name.
