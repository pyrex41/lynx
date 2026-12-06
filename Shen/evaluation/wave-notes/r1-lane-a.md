# R1 lane A — corrected OTP 29 original-law ledger

## Scope and reproducibility

This worktree was rebased onto `9c54eedf49e8078b2f27de809557dc19c647ac3b`. The clean-archive refresh was run with the rebased source and a checker built from that same archive. The pinned reference is `c17d7f8dffcd1dba5baf62c1262352f0383d1796`, OTP 29.1.2 / Elixir 1.20.4. The inventory has 113 rows; the refresh validates the 61 referenced source-file hashes before generating captures.

`derive_certificates.py` regenerates `certificates.json` without reading the old map: it uses the committed `original-wave-2026-12-05.json` mapping, current captured `proof.source` attachments whose source hashes match committed examples, matching committed `otp29_*.sexp` proof files, and `svbench_ackermann04.sexp`. The new `otp29_sequence_formula.sexp` is the output of the committed sequence probe. The generator emits only source-backed certificates; the ledger still decides exact translation correspondence. The 15 current-tree invocations are capture-only (`LYNX_SHEN_HOST=/bin/false`); their verdict output is discarded and is not passed to `check_original_laws.py`. No ported-example verdict evidence or old checker evidence is used.

The sequence proof file was generated and tested with:

```sh
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/lynx-r1-defect-test && mkdir -p /tmp/lynx-r1-sequence-certificate && env -u LYNX_SHEN_CHECKER MIX_ENV=test LYNX_BACKEND=shen LYNX_CACHE=0 LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit LYNX_SEQUENCE_CERTIFICATE_DIR=/tmp/lynx-r1-sequence-certificate mix test test/lynx/shen_sequence_contract_probe_test.exs'
```

The probe passed 20 tests; its emitted certificate was committed as `Shen/proofs/otp29_sequence_formula.sexp` and is consumed byte-for-byte from that file.

## Clean-archive commands

```sh
git archive HEAD | docker exec -i lynx-shen-otp29 sh -lc 'mkdir -p /tmp/lynx-r1-committed-archive && tar -xf - -C /tmp/lynx-r1-committed-archive'
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/lynx-r1-committed-archive && LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit LYNX_SHEN_YGGDRASIL=/tmp/lynx-otp29-build/Shen/.tools/yggdrasil python3 Shen/scripts/runner.py build-checker'
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/lynx-r1-committed-archive && LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit LYNX_SHEN_CHECKER=/tmp/lynx-r1-committed-archive/Shen/build/checker/lynx-shen-checker LYNX_EVIDENCE_ROOT=/tmp/lynx-r1-committed-evidence Shen/evaluation/refresh_ledger.sh --otp 29'
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/lynx-r1-committed-archive && python3 Shen/evaluation/derive_certificates.py --inventory Shen/evaluation/original-law-inventory.json --wave Shen/evaluation/original-wave-2026-12-05.json --proofs Shen/proofs --examples examples --captures /tmp/lynx-r1-committed-evidence/ported-captures --otp 29 --out /tmp/lynx-r1-committed-evidence/certificates-repeat.json && cmp Shen/evaluation/certificates.json /tmp/lynx-r1-committed-evidence/certificates-repeat.json'
```

The final `cmp` succeeded: regeneration is byte-for-byte deterministic. The native checker built successfully (3,150,984 bytes; 178 retained kernel definitions).

## Counts and reconciliation

The generated certificate map has 38 entries; all 38 replayed as `host=verified` and `native=verified`. `ackermann03/1` now uses the exact bytes of `Shen/proofs/svbench_ackermann03.sexp`; both Ackermann03 and Ackermann04 rows are `verified`.

| Baseline / transition | Verified rows | Reconciliation |
|---|---:|---|
| Earlier replay-only ledger | 28 | Included the temporary-map `QueueProofsTest.split_preserves_ordered_partition/2` row. |
| Recoverable original-wave rows | +10 | Restored from the 10 committed wave mappings below; these were also present in the earlier combined 38 via example-run evidence. |
| Ackermann04 | +1 | Replayed from committed `Shen/proofs/svbench_ackermann04.sexp`. |
| Unsourceable old row | −1 | `QueueProofsTest.split_preserves_ordered_partition/2` has no committed Shen certificate or Shen proof attachment; its old temporary-map value is not reproducible from committed sources. Its current status is `host_original_verdict_missing`. |
| Corrected committed-source replay | **38** | `28 − 1 + 10 + 1`; the expected 39 is not claimed because the queue-split certificate cannot pass the source guard. |
| Earlier combined ledger | 38 | Was 28 replay rows plus 10 ported-example verdict rows. Current verified set is that 38-row set minus queue-split, plus Ackermann04; the 10 wave rows now replay directly from committed sources. |

The 10 wave mappings restored/replayed are:

| Law | Committed certificate source |
|---|---|
| `Elixir.CalendarISOProofsTest.laws.quarter_contains_month/3` | `Shen/proofs/calendar_iso_quarter.sexp` |
| `Elixir.CalendarISOProofsTest.laws.twelve_months_in_year/1` | `Shen/proofs/calendar_iso_months.sexp` |
| `Elixir.CalendarProofsTest.laws.seconds_to_time_roundtrips/3` | `Shen/proofs/otp_calendar_time_roundtrip.sexp` |
| `Elixir.FloatProofsTest.laws.finite_extrema_bound_every_float/1` | `Shen/proofs/float_finite_bounds.sexp` |
| `Elixir.QueueProofsTest.laws.front_insert_peek/2` | `Shen/proofs/queue_structural.sexp` |
| `Elixir.QueueProofsTest.laws.reverse_exchanges_ends/2` | `Shen/proofs/queue_structural.sexp` |
| `Elixir.QueueProofsTest.laws.reverse_involution/1` | `Shen/proofs/queue_structural.sexp` |
| `Elixir.RandProofsTest.laws.shuffle_short_consumes_nothing/3` | `Shen/proofs/shuffle_short_probe.shen` |
| `Elixir.SVBench.AckermannTest.laws.ackermann03/1` | `Shen/proofs/svbench_ackermann03.sexp` |
| `Elixir.StringProofsTest.laws.next_codepoint_recovers_prefix/2` | `Shen/proofs/string_next_codepoint.sexp` |

Status changes against the earlier combined 38-row ledger, with every difference accounted for:

- `Elixir.SVBench.AckermannTest.laws.ackermann04/2`: `host_original_verdict_missing` → `verified`, using the committed Ackermann04 proof file.
- `Elixir.QueueProofsTest.laws.split_preserves_ordered_partition/2`: `verified` → `host_original_verdict_missing`; the only previously used certificate was in the temporary map and has no committed-file or proof-attachment source.
- `Elixir.DecimalProofsTest.laws.integer_compare/2`, `integer_round_trip/1`, and `same_exponent_compare/5`: `reference_translation_missing` → `host_original_verdict_missing`; the clean OTP 29 capture now contains their translations, but there is no matching certificate evidence.
- `Elixir.FailedProofTest.laws.false_is_true/0` and `Elixir.InvalidProofTest.laws.true_is_true/0`: `negative_control_verified` → `negative_control_pending`; the old verdicts depended on temporary certificates that have no committed proof source, and no example verdict evidence is used here.

The ten wave rows above changed evidence provenance from example-run evidence in the earlier combined ledger to exact replay from committed sources; their verdict remains verified. No other row changed status between the previous combined ledger and this clean-archive ledger.

Exact refresh summary:

```text
Validated 113 inventory rows and 61 pinned source files.
Captured 111 of 112 laws requiring translation; 1 have no reference translation.
  missing capture: Elixir.FloatProofsTest.laws.ratio_exact_reduced_and_total/1
Generated 38 certificates from committed sources (31 captured example proof attachments, 10 checkpoint mappings, OTP 29 proof files, and Ackermann04).
No committed certificate source for 71 of 109 expected-verified inventory laws.
Validated and recorded the failed-translation negative control.
{
  "counts": {
    "host_original_verdict_missing": 70,
    "negative_control_pending": 3,
    "negative_control_verified": 1,
    "reference_translation_missing": 1,
    "verified": 38
  },
  "law_rows": 113,
  "passing_certificates": 38,
  "ledger": "/tmp/lynx-r1-committed-evidence/ledger-29.json"
}
Capture commands with nonzero exit: 61 (captures were validated above).
Capture-only ported-source invocations: 15; their verdict output was not used.
Replay exit: 0; ledger checker exit: 1 (exit 1 denotes unresolved reason-coded rows).
Wrote /tmp/lynx-r1-committed-evidence/ledger-29.json
```

The refresh script itself exited 0. The checker returns 1 because unresolved rows remain; their reason codes follow.
The exact generated snapshot is committed at `Shen/evaluation/ledger-29.json`.

## Every row whose status is not `verified`

### `host_original_verdict_missing` (70)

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
- `Elixir.CalendarISOProofsTest.laws.time_fraction_bounds/5`
- `Elixir.CalendarISOProofsTest.laws.time_fraction_roundtrips/5`
- `Elixir.CalendarISOProofsTest.laws.year_of_era_roundtrips/1`
- `Elixir.CalendarProofsTest.laws.gregorian_days_roundtrip/1`
- `Elixir.CalendarProofsTest.laws.iso_week_number_valid_date/1`
- `Elixir.CalendarProofsTest.laws.seconds_to_daystime_roundtrips/1`
- `Elixir.DecimalProofsTest.laws.integer_compare/2`
- `Elixir.DecimalProofsTest.laws.integer_round_trip/1`
- `Elixir.DecimalProofsTest.laws.same_exponent_compare/5`
- `Elixir.FloatProofsTest.laws.decimal_rounding_preserves_exact_integers/2`
- `Elixir.GbTreesProofsTest.laws.balance_preserves_observations/2`
- `Elixir.IntegerProofsTest.laws.digits_round_trip/2`
- `Elixir.IntegerProofsTest.laws.gcd_characterization/3`
- `Elixir.IntegerProofsTest.laws.popcount_total_and_bounded/1`
- `Elixir.JsonProofsTest.laws.json_roundtrip/1`
- `Elixir.ListsProofsTest.laws.sort_contract_holds/2`
- `Elixir.QueueProofsTest.laws.split_preserves_ordered_partition/2`
- `Elixir.RandProofsTest.laws.shuffle_permutes/4`
- `Elixir.RangeProofsTest.laws.extended_gcd_obeys_bezout/2`
- `Elixir.RangeProofsTest.laws.shift_obeys_translation_laws/6`
- `Elixir.RangeProofsTest.laws.split_preserves_ordered_partition/5`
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
- `Elixir.TaskProofsTest.laws.await_drains_reply/0`
- `Elixir.TaskProofsTest.laws.await_many_drains_replies/0`
- `Elixir.TaskProofsTest.laws.double_in_task_doubles/1`
- `Elixir.TaskProofsTest.laws.double_or_timeout_doubles/1`
- `Elixir.TaskProofsTest.laws.ignore_drains_reply/0`
- `Elixir.WorkersProofsTest.laws.sum_workers_is_three/0`

### `negative_control_pending` (3)

- `Elixir.DeadlockTest.laws.receives_reply/0`
- `Elixir.FailedProofTest.laws.false_is_true/0`
- `Elixir.InvalidProofTest.laws.true_is_true/0`

### `negative_control_verified` (1)

- `Elixir.FailedTranslationTest.laws.load_nif_succeeds/0`

### `reference_translation_missing` (1)

- `Elixir.FloatProofsTest.laws.ratio_exact_reduced_and_total/1`

Remaining obligation: obtain committed proof sources/evidence for the 70 `host_original_verdict_missing` rows, including the unsourceable queue-split law; supply a valid proof source for the three pending negative controls; and translate `Float.reduce_to_ratio/3` to close the missing reference capture. The 38 positive verifications are not represented as 39.
