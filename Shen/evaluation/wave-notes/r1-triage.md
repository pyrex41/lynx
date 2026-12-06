# R1 triage — OTP 29

## Result

Triage covers all 74 non-verified ledger rows. No in-scope missing law had an
accepting probe, so **provable-now: 0**. The defensible R1 floor remains **39
of 113 laws**, the verified/replay-only baseline. The plan's 73-law target is
aspirational and is not supported by these probes.

| Class | Rows |
| --- | ---: |
| `provable-now` | 0 |
| `needs-rule` | 31 |
| `concurrency-gated` | 2 |
| `api-absent` | 0 |
| `translation-missing` | 2 |
| `negative-control-pending` | 3 |
| `out-of-scope-r2` | 36 |
| **Total** | **74** |

`translation-missing: 2` includes the one positive Float law whose
`Float.reduce_to_ratio/3` reference translation is absent, plus the already
verified negative translation control (`load_nif_succeeds`). The latter is
intentionally non-translatable; it is not an unproved positive law.

The 36 R2 exclusions are 27 SVBench rows, 5 Task rows, and 4 self-kill rows,
as listed in `release-plan-v2.md`. All three pending negative controls remain
rejection requirements, not candidates for acceptance.

## Ranked blockers

Counts below are laws with the same observed trace, not a promise that one
rule alone will complete every proof.

| Rank | Capability / blocker | Laws |
| ---: | --- | ---: |
| 1 | Decide an earlier symbolic pattern (`blocked earlier pattern is undecidable`) | 15 |
| 2 | Refine a symbolic predicate (`blocked symbolic predicate is undecided`) | 7 |
| 3 | Numeric case/refinement: 3 symbolic integer operations require concrete integers, plus 1 addition requires a known numeric case | 4 |
| 4 | Complete term-order refinement for comparison | 2 |
| 4 | Admit the blocked spawn/send program shapes | 2 |
| 6 | Float-segment value refinement | 1 |
| — | No goal-level trace; blocker remains undetermined | 2 |

## Highest-value next actions

1. Investigate and implement a targeted symbolic earlier-pattern decision
   rule. It matches the largest repeated blocker (15 laws); keep each original
   `requires` and `expects` unchanged while validating it.
2. Add symbolic-predicate refinement for the seven laws whose trace says the
   predicate is undecided.
3. Investigate a numeric-case refinement path for the three concrete-integer
   operation failures and the one known-numeric-case addition failure. The
   term-order and spawn/send gates are the next two-law blockers.

The JSON records the exact law, ledger status, evidence, trace blocker, and
next step for every row. The two rows with no goal-level trace are explicitly
`needs-rule` / `undetermined`; they are not assigned a guessed capability.

## Probe notes

`Shen/evaluation/probe_law.py` was smoke-tested with an accepting `(normalize)`
probe on the already-verified `ReverseProofsTest.reverse_empty/1`; that is
only a driver check and does not increase the R1 floor. The original missing
laws were probed with their unchanged declarations. None accepted.

The following three representative probes decided the largest repeated
blockers:

```sh
python3 Shen/evaluation/probe_law.py --example examples/bloom_filter.exs --module BloomFilterProofsTest --name no_false_negatives --certificate-text '(normalize)'
```

```sh
python3 Shen/evaluation/probe_law.py --example examples/elixir/integer.exs --module IntegerDigitsProofsTest --name digits_round_trip --certificate-text '(cases-integer "integer" (normalize) (vacuous))'
```

```sh
python3 Shen/evaluation/probe_law.py --example examples/elixir/calendar_iso.exs --module CalendarISOProofsTest --name date_conversion_roundtrips_every_day --certificate-text '(normalize)'
```

The integer ledger row names `Elixir.IntegerProofsTest`, but the original
`digits_round_trip/2` declaration is in `IntegerDigitsProofsTest`. The probe
driver now fails closed if a requested law/module is absent; the evidence uses
the source module and the JSON preserves the ledger identity with this
mismatch noted.

For `examples/deps/decimal.exs`, the driver uses `elixir` rather than `mix run`
because that example uses `Mix.install/2`, which Mix rejects inside a Mix
project. Other probes use the pinned `mix run` container recipe.
