# Original gcd02 divisibility law

`Shen/proofs/svbench_gcd02.sexp` proves the original `gcd02` law with its
unchanged assumptions and expectation. The original source remains untouched.
Regenerate the certificate with:

```sh
python3 Shen/proofs/elaborate_gcd02.py > Shen/proofs/svbench_gcd02.sexp
```

The original compilation includes the recursive `checked_gcd` and `divides`
functions. For positive inputs, positive-pair induction proves an exact
`checked_gcd(a, b) = d` return with positive integer `d` and checked
nonnegative quotient witnesses `a = d*q` and `b = d*t`. Each recursive
subtraction uses the checked hypothesis and reconstructs the changed
argument's quotient by adding the other quotient. A separate nonnegative
induction checks that the **actual** `divides(d, d*q)` function returns true
for positive integer `d`; the final proof substitutes the checked equation
and then evaluates the original expectation with both exact return facts.

Shared checker changes for review:

* `factor-sum` derives `T = D*(Q+R)` only from independently checked integer
  equations `K = D*Q` and `T-K = D*R`, with every operand scoped and typed.
* `rewrite-integer` requires a checked exact equality, integer operands,
  scoped and capture-free substitution, and a proof of the substituted goal.
* The numeric comparator recognizes `D <= D*Q` for `D >= 0`, `Q >= 1`, with
  recursively checked integer operands. It does not assume a strict bound.

The probe requires the original law to pass before checking any mutation.
OTP evaluates the unchanged original for all 400 positive pairs in `1..20`
and confirms that negating the expectation is false at `(12, 8)`; both
checkers reject that mutation.

```sh
bash ../lynx-shen-team python3 Shen/evaluation/gcd02_original_probe.py \
  --certificate Shen/proofs/svbench_gcd02.sexp
bash ../lynx-shen-team Shen/bin/lynx-shen build-checker
bash ../lynx-shen-team python3 Shen/evaluation/gcd02_original_probe.py \
  --certificate Shen/proofs/svbench_gcd02.sexp \
  --checker /tmp/teams-shen-resume-mccarthy/Shen/build/checker/lynx-shen-checker
```

The native path depends on the worktree name. `LYNX_CACHE=0` is set by the
probe; no proof-result cache is used.
