# Recursive multiplication commutativity

`Shen/proofs/svbench_mult_commutative.sexp` checks the unchanged
`mult_commutative_2` expression. Its source is
`Shen/proofs/elaborate_mult_commutative.py`; regenerate with
`python3 Shen/proofs/elaborate_mult_commutative.py > Shen/proofs/svbench_mult_commutative.sexp`.

The certificate proves exact returns for every signed integer second argument:
`mult(a, b)` returns `a * b` for `b >= 0`, and `a * (-b)` for `b <= 0`.
The first is by nonnegative induction. The second uses negative induction and
the first relation on `-b`. Both factors are explicitly known integers. The
law's four sign branches establish checked exact returns for **both** calls
before evaluating the original expectation. In the positive branch, the
existing symbolic product equality checks commutativity. Elsewhere, a
two-branch split on the total Erlang inequality allows the subsequent
positivity tests to settle the result, without skipping either multiplication.

Shared checker changes for lead review:

* A nonpositive integer's negation is a nonnegative witness; structured
  negation and product proposition values require scoped integer operands.
* `cases-erlang-inequality` checks both boolean outcomes for two scoped
  values. The runtime consumes those checked `/=` facts, as it already does
  for ordering facts. The rule does not assert which outcome holds.

The scratch driver preserves the original law and function, selects
`backend: :shen`, and substitutes only its proof and Lean-only termination
suffix. After the original is accepted, it checks both an expectation
mutation and a recursive-function mutation. OTP demonstrates each is false at
`(2, 3)` before the checker is required to reject it.

```sh
bash ../lynx-shen-team python3 Shen/evaluation/mult_commutative_probe.py \
  --certificate Shen/proofs/svbench_mult_commutative.sexp
bash ../lynx-shen-team Shen/bin/lynx-shen build-checker
bash ../lynx-shen-team python3 Shen/evaluation/mult_commutative_probe.py \
  --certificate Shen/proofs/svbench_mult_commutative.sexp \
  --checker /tmp/teams-shen-resume-mccarthy/Shen/build/checker/lynx-shen-checker
```

The native path depends on the worktree name; use the path printed by the
build command.
