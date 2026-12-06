# R1 lane D: opt-in explanation trace for the production Shen checker

Worktree: `/private/tmp/lynx-r1-d-explain`, base `9c54eedf`.

## Flag

`LYNX_SHEN_EXPLAIN=1` enables the trace. Unset, or any other value, leaves the
checker unchanged. The runner forwards the flag as `-e (set *lynx-explain* true)`
in `host_command()` (`Shen/scripts/runner.py`). Shen cannot read the environment
itself, so the runner is the only place it is read.

The trace goes to stderr only. `run()` captures stderr to `checker.log` in the
output directory, so it never touches the verdict JSON or stdout.

The native checker binary (`--checker`) does not forward the flag, so the trace
is available only through the host path (`host_command`).

## What the trace shows

For a rejected law, `Shen/shen/kernel.shen` (`sk.verify-laws`) writes:

1. a header: the law key, the certificate form, and the statement;
2. one event per failed goal, recorded at the two places where a subgoal can fail:
   - `sj.check-context` (`Shen/shen/return_judgment.shen`): `goal-failed` with the
     goal, the remaining proof, the refinement facts, and the context;
   - the `normalize` clause of `sk.rule` (`Shen/shen/kernel.shen`):
     `normalize-failed` with the expectation, the parameters, the refinements, and
     the evaluated helper result.

Events are buffered per law and printed only if that law is rejected. Verdicts are
unchanged; the buffer is a global (`*lynx-explain-log*`) written only when the
flag is set.

## Commands

```
export LYNX_SHEN_HOST=/private/tmp/lynx-shenjit-build/src/build/shen-jit
cd Shen
make verify                                 # flag unset
LYNX_SHEN_EXPLAIN=1 make verify             # flag set
bin/lynx-shen fixture ../test/fixtures/translations/sum.json \
  --proofs /private/tmp/lane-d/fail/sum-bad.sexp --out /private/tmp/lane-d/on-deep
cat /private/tmp/lane-d/on-deep/checker.log    # flag set, failing certificate
python3 -m unittest discover -s tests
python3 evaluation/check_trust_card.py
```

`make -C Shen test` runs the `mix` suites and was not run here.
`LYNX_SHEN_HOST` points to a `shen-jit` 0.13 host built from the pinned
`shen-native-byte-lane` source. The host is outside the repo.

## Passing output

`make verify`, flag unset:

```
Shen verified 3 original Lynx laws.
Shen verified 1 original Lynx laws.
Shen verified 2 original Lynx laws.
```

`LYNX_SHEN_EXPLAIN=1 make verify` (flag set):

```
Shen verified 3 original Lynx laws.
Shen verified 1 original Lynx laws.
Shen verified 2 original Lynx laws.
```

Verdict bytes (`build/*/verdict.json`) for the three fixtures match the base
commit `9c54eedf`, both with the flag unset and with it set (`cmp`, all identical).

Trust card (`evaluation/check_trust_card.py`):

```
dispatch rules: 8; loaded modules: 52; reachable defines: 1595
card rows: 137
trust card matches the production dispatcher
```

## Failing certificate

Certificate: `proofs/sum.sexp` with `sum_singleton` replaced by
`(cases-integer "x" (normalize) (normalize))`
(`/private/tmp/lane-d/fail/sum-bad.sexp`). Both branches of the integer case
are `normalize`, so the non-integer branch cannot prove `sum_singleton_ensures`.

Verdict (flag set and unset; identical bytes):

```
{"status":"rejected","error":"certificate does not prove the original Lynx theorem: Erlang.sum.laws.sum_singleton/1"}
```

Trace, `checker.log`, flag set:

```
{"status":"rejected","error":"certificate does not prove the original Lynx theorem: Erlang.sum.laws.sum_singleton/1"}
lynx-explain: rejected law=[Erlang.sum.laws sum_singleton 1] certificate=[cases-integer x [normalize] [normalize]] statement=[law [Erlang.sum.laws sum_singleton 1] [x] [Erlang.sum sum_singleton_requires] [Erlang.sum sum_singleton_ensures]]
normalize-failed expectation=[Erlang.sum sum_singleton_ensures] params=[x] refinements=[[x noninteger]] evaluated=[blocked addition requires a known numeric case]
```

The last line identifies the failing subterm: the `normalize` form on the
non-integer branch of `cases-integer x`, which must prove
`sum_singleton_ensures` with `x` refined to `noninteger`. The helper cannot
evaluate `sum([x])` on that branch and returns `blocked addition requires a
known numeric case`.

## What the trace reveals, and what it does not

Reveals:
- the law, the certificate form that was entered, and the full statement;
- for a failed `normalize` clause: the expectation, the parameters, the
  refinement facts in scope, and the exact evaluated helper result;
- for a failed `sj.check-context` goal: the goal, the remaining proof, the
  refinements, and the context.

Does not reveal:
- which inner `and` in `sk.rule` or `sj.derive-scoped` returned `false`. The
  rule clauses return only a boolean, so only the instrumented points can
  report;
- the failing subgoal of the other `sk.rule` clauses (`cases-integer-sign`,
  `cases-integer-bound`, `cases-integer-parity`, `cases-float`, `vacuous`,
  `returns`). A failure in those clauses shows only the enclosing law and
  form, or the `no goal-level event` line;
- the rest of the certificate text, beyond the header's form. The remaining
  form is the current clause's pattern, not a suffix list;
- anything from the native binary path.

Acceptance is unchanged: the instrumentation is guarded by `sj.explaining?`
and writes only to stderr. No accept or reject decision was changed.

## Unit tests

`make -C Shen test` runs `mix` suites and is not run here; the Python suite
was run instead, from the repository root, all 56 `Shen/tests/test_*.py`
modules, via `/private/tmp/lane-d/runmods.py`:

```
base 9c54eedf:  modules 56 ran 287 failures 1 errors 25
edited tree:    modules 56 ran 287 failures 1 errors 25
```

The failing and erroring test names are identical on both trees (26 entries;
for example `test_basic_root_rule_mutations` fails to import
`audit_single_root_json`). These are pre-existing environment failures on the
base commit, not regressions from this change.
