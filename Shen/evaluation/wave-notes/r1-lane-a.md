# R1 lane A — OTP 29 original-law ledger

## Reproduction

Pinned reference: `c17d7f8dffcd1dba5baf62c1262352f0383d1796`; OTP 29.1.2 / Elixir 1.20.4. The committed inventory contains 113 rows and hashes for 61 source files. The refresh script checks every reference source hash before capture and copies reference `examples/` into a temporary copy of the clean archive; it does not modify the reference checkout.

The committed inventory was generated from the repository root with:

```sh
elixir Shen/evaluation/original_laws.exs > /private/tmp/lynx-r1-a-ledger/inventory.local.json
cp /private/tmp/lynx-r1-a-ledger/inventory.local.json Shen/evaluation/original-law-inventory.json
```

The clean-archive test used these exact commands:

```sh
git archive HEAD | docker exec -i lynx-shen-otp29 sh -lc 'mkdir -p /tmp/lynx-r1-lane-a-release-archive && tar -xf - -C /tmp/lynx-r1-lane-a-release-archive'
cd /tmp/lynx-r1-lane-a-release-archive
LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit LYNX_SHEN_YGGDRASIL=/tmp/lynx-otp29-build/Shen/.tools/yggdrasil python3 Shen/scripts/runner.py build-checker
LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit LYNX_SHEN_CHECKER=/tmp/lynx-r1-lane-a-release-archive/Shen/build/checker/lynx-shen-checker LYNX_EVIDENCE_ROOT=/tmp/lynx-r1-lane-a-release-evidence Shen/evaluation/refresh_ledger.sh --otp 29
```

Reference, evidence, checker, and host paths can be overridden with `--reference-tree`, `--evidence-root`, `--checker`, and `--host` (or `LYNX_SHEN_CHECKER` / `LYNX_SHEN_HOST`).

## Exact ledger result

The checker produced 113 rows. Exactly 28 certificate entries passed both host and native checks; the certificate file has 38 entries, 33 keys match inventory laws, and 5 of those matching entries were rejected. Five remaining map keys are outside this inventory. In all, 85 laws have a status other than `verified`.

```text
Validated 113 inventory rows and 61 pinned source files.
Captured 111 of 112 laws requiring translation; 1 have no reference translation.
  missing capture: Elixir.FloatProofsTest.laws.ratio_exact_reduced_and_total/1
Validated and recorded the failed-translation negative control.
{
  "counts": {
    "host_original_verdict_missing": 80,
    "negative_control_pending": 1,
    "negative_control_verified": 3,
    "reference_translation_missing": 1,
    "verified": 28
  },
  "law_rows": 113,
  "passing_certificates": 28,
  "ledger": "/tmp/lynx-r1-lane-a-release-evidence/ledger-29.json"
}

Capture commands with nonzero exit: 61 (captures were validated above).
Replay exit: 1; ledger checker exit: 1 (exit 1 denotes unresolved reason-coded rows).
Wrote /tmp/lynx-r1-lane-a-release-evidence/ledger-29.json
Refresh script exit: 0.
```

All 61 source runs exited 2; their logs and the 111 produced captures were retained and validated. Ordinary proof runs reached the expected unavailable `lake` runner; the failed-translation law was separately checked as a negative control. Native checker build succeeded: 3,150,984 bytes, 178 retained kernel definitions. This is a native+host ledger, not a host-only result.

## Every law not `verified`

The following are exact ledger status/reason codes:

### `host_original_verdict_missing` (80)

- `Elixir.ArrayProofsTest.laws.set_obeys_update_contract/4`
- `Elixir.Base64ProofsTest.laws.encoding_roundtrip/1`
- `Elixir.BinaryProofsTest.laws.hex_roundtrip/2`
- `Elixir.BloomFilterProofsTest.laws.accepted_queries/1`
- `Elixir.BloomFilterProofsTest.laws.insert_keeps_members/3`
- `Elixir.BloomFilterProofsTest.laws.no_false_negatives/2`
- `Elixir.BloomFilterProofsTest.laws.union_from_lists/4`
- `Elixir.CalendarISOProofsTest.laws.date_conversion_roundtrips_every_day/1`
- `Elixir.CalendarISOProofsTest.laws.date_from_iso_days_total/1`
- `Elixir.CalendarISOProofsTest.laws.days_in_month_bounds/2`
- `Elixir.CalendarISOProofsTest.laws.leap_year_cycle/1`
- `Elixir.CalendarISOProofsTest.laws.quarter_contains_month/3`
- `Elixir.CalendarISOProofsTest.laws.time_fraction_bounds/5`
- `Elixir.CalendarISOProofsTest.laws.time_fraction_roundtrips/5`
- `Elixir.CalendarISOProofsTest.laws.twelve_months_in_year/1`
- `Elixir.CalendarISOProofsTest.laws.year_of_era_roundtrips/1`
- `Elixir.CalendarProofsTest.laws.gregorian_days_roundtrip/1`
- `Elixir.CalendarProofsTest.laws.iso_week_number_valid_date/1`
- `Elixir.CalendarProofsTest.laws.seconds_to_daystime_roundtrips/1`
- `Elixir.CalendarProofsTest.laws.seconds_to_time_roundtrips/3`
- `Elixir.DecimalProofsTest.laws.integer_compare/2`
- `Elixir.DecimalProofsTest.laws.integer_round_trip/1`
- `Elixir.DecimalProofsTest.laws.same_exponent_compare/5`
- `Elixir.FloatProofsTest.laws.decimal_rounding_preserves_exact_integers/2`
- `Elixir.FloatProofsTest.laws.finite_extrema_bound_every_float/1`
- `Elixir.GbTreesProofsTest.laws.balance_preserves_observations/2`
- `Elixir.IntegerProofsTest.laws.digits_round_trip/2`
- `Elixir.IntegerProofsTest.laws.gcd_characterization/3`
- `Elixir.IntegerProofsTest.laws.popcount_total_and_bounded/1`
- `Elixir.JsonProofsTest.laws.json_roundtrip/1`
- `Elixir.ListsProofsTest.laws.sort_contract_holds/2`
- `Elixir.QueueProofsTest.laws.front_insert_peek/2`
- `Elixir.QueueProofsTest.laws.reverse_exchanges_ends/2`
- `Elixir.QueueProofsTest.laws.reverse_involution/1`
- `Elixir.RandProofsTest.laws.shuffle_permutes/4`
- `Elixir.RandProofsTest.laws.shuffle_short_consumes_nothing/3`
- `Elixir.RangeProofsTest.laws.extended_gcd_obeys_bezout/2`
- `Elixir.RangeProofsTest.laws.shift_obeys_translation_laws/6`
- `Elixir.RangeProofsTest.laws.split_preserves_ordered_partition/5`
- `Elixir.SVBench.AckermannTest.laws.ackermann03/1`
- `Elixir.SVBench.AckermannTest.laws.ackermann04/2`
- `Elixir.SVBench.BresenhamLlTest.laws.bresenham_ll/2`
- `Elixir.SVBench.CohencuLLTest.laws.cohencu_ll/1`
- `Elixir.SVBench.CohendivLlTest.laws.cohendiv_ll/2`
- `Elixir.SVBench.DijkstraUTest.laws.dijkstra_u/1`
- `Elixir.SVBench.Divbin2Test.laws.divbin2/1`
- `Elixir.SVBench.Egcd2LlTest.laws.egcd2_ll/2`
- `Elixir.SVBench.Egcd3LlTest.laws.egcd3_ll/2`
- `Elixir.SVBench.EgcdLlTest.laws.egcd_ll/2`
- `Elixir.SVBench.Fermat1LlTest.laws.fermat1_ll/2`
- `Elixir.SVBench.Fermat2LlTest.laws.fermat2_ll/2`
- `Elixir.SVBench.Geo1LLTest.laws.geo1_ll/2`
- `Elixir.SVBench.Geo2LLTest.laws.geo2_ll/2`
- `Elixir.SVBench.Geo3LLTest.laws.geo3_ll/3`
- `Elixir.SVBench.Hard2Test.laws.hard2/1`
- `Elixir.SVBench.HardLlTest.laws.hard_ll/2`
- `Elixir.SVBench.KnuthTest.laws.knuth/2`
- `Elixir.SVBench.Lcm1Test.laws.lcm1/2`
- `Elixir.SVBench.Lcm2Test.laws.lcm2/2`
- `Elixir.SVBench.MannadivTest.laws.mannadiv/2`
- `Elixir.SVBench.Prod4brLlTest.laws.prod4br_ll/2`
- `Elixir.SVBench.ProdbinLlTest.laws.prodbin_ll/2`
- `Elixir.SVBench.Ps2LLTest.laws.ps2_ll/1`
- `Elixir.SVBench.Ps3LLTest.laws.ps3_ll/1`
- `Elixir.SVBench.Ps4LLTest.laws.ps4_ll/1`
- `Elixir.SVBench.Ps5LLTest.laws.ps5_ll/1`
- `Elixir.SVBench.Ps6LLTest.laws.ps6_ll/1`
- `Elixir.SVBench.Sqrt1LLTest.laws.sqrt1_ll/1`
- `Elixir.SelfKillProofsTest.laws.self_kill_is_final/0`
- `Elixir.SelfKillProofsTest.laws.self_signal_is_either/0`
- `Elixir.SelfKillProofsTest.laws.self_signal_may_exit/0`
- `Elixir.SelfKillProofsTest.laws.self_signal_may_survive/0`
- `Elixir.ServerProofsTest.laws.double_all_doubles/1`
- `Elixir.StringProofsTest.laws.next_codepoint_recovers_prefix/2`
- `Elixir.TaskProofsTest.laws.await_drains_reply/0`
- `Elixir.TaskProofsTest.laws.await_many_drains_replies/0`
- `Elixir.TaskProofsTest.laws.double_in_task_doubles/1`
- `Elixir.TaskProofsTest.laws.double_or_timeout_doubles/1`
- `Elixir.TaskProofsTest.laws.ignore_drains_reply/0`
- `Elixir.WorkersProofsTest.laws.sum_workers_is_three/0`

### `negative_control_pending` (1)

- `Elixir.DeadlockTest.laws.receives_reply/0`

### `negative_control_verified` (3)

- `Elixir.FailedProofTest.laws.false_is_true/0`
- `Elixir.FailedTranslationTest.laws.load_nif_succeeds/0`
- `Elixir.InvalidProofTest.laws.true_is_true/0`

### `reference_translation_missing` (1)

- `Elixir.FloatProofsTest.laws.ratio_exact_reduced_and_total/1`

Notes on the open reason codes:

- `reference_translation_missing`: `Float.reduce_to_ratio/3` is not translated, so the exact reference theorem capture could not be produced.
- `negative_control_pending`: the deadlock example was rejected as an initial stuck receive, but generic rejection is not enough to establish the intended deadlock semantics.
- `host_original_verdict_missing`: no matching successful host/native verdict receipt exists for that exact original translation; this includes positive certificates that were rejected.

Remaining obligation: obtain matching certificates/verdict evidence for the 80 `host_original_verdict_missing` laws, translate `Float.reduce_to_ratio/3` to close the missing reference capture, and add an explicit deadlock-semantics negative-control receipt. The ledger is reproducible and fully reason-coded, but G0 is not a fully verified 113-law ledger.
