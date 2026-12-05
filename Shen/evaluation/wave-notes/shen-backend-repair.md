# Shen backend repair lanes

This note records cherry-picks of repaired rule lanes onto `shen-backend`.
It does not declare the release complete. The release ledger was not
refreshed, and this note does not report ledger counts.

## Cherry-picks

The quotient lane was applied with `git cherry-pick -x` onto
`7a5190cd61cf9b8db29aab698efe914466508a55`. The sort lane and its measure
repair were then applied onto the quotient-integrated tree. Both lanes
conflicted only in `Shen/shen/return_judgment.shen`; the conflict was two
independent certificate clauses and both were kept. The resulting trees match
the source commits apart from that union.

| Lane | Source SHA | Integrated SHA |
| --- | --- | --- |
| quotient | `f59bd4426ad447a909b08963bb4e12a9d080ee14` | `64a61a51769485a3c11945b6acef5553a70311aa` |
| sort | `c2797858c2f1b9ceab0ba21482dfa12a19caf16e` | `fd5adb3f` |
| sort measure repair | `e1802165` | `65bf1b82` |

## Acceptance commands re-run

After the cherry-picks, both lane commands were re-run on the integrated tree.
Exit code 0 for both.

- quotient: `Shen/evaluation/accept_digits_round_trip.sh` printed
  `OTP: original digits_round_trip holds on 6 samples, including negatives; mutation === integer + 1 is false`,
  `original digits_round_trip/2 accepted`, `false mutation rejected`, and
  `digits(Q, Q) certificate rejected`, then `Result: 9 passed, 6 skipped`.
- sort: `Shen/scripts/accept_sort_contract.sh` printed `otp orig=true enum=true mut=false`, `translated`, and `accepted`.
  The script also rejects an identity `merge2_1` self-call that still normalizes
  to the model; disabling the new measure clause makes that mutation verify,
  so the rejection is the smaller-measure rule.

## Release ledger

The release ledger was not refreshed. This note does not report ledger counts.
