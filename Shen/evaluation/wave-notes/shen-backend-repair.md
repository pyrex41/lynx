# Shen backend repair lanes

This note records cherry-picks of repaired rule lanes onto `shen-backend`.
It does not declare the release complete. The release ledger was not
refreshed, and this note does not report ledger counts.

## Cherry-picks

Each lane was applied with `git cherry-pick -x` onto
`7a5190cd61cf9b8db29aab698efe914466508a55`, in this order. A conflict would
have stopped the stack; this lane applied cleanly. The resulting tree matches
the source commit.

| Lane | Source SHA | Integrated SHA |
| --- | --- | --- |
| quotient | `f59bd4426ad447a909b08963bb4e12a9d080ee14` | `64a61a51769485a3c11945b6acef5553a70311aa` |

## Acceptance commands re-run

After the cherry-pick, the quotient lane command was re-run. Exit code 0.

- quotient: `/tmp/lynx-shen-wave4-quotient/Shen/evaluation/accept_digits_round_trip.sh`
  printed `OTP: original digits_round_trip holds on 6 samples, including negatives; mutation === integer + 1 is false`, `original digits_round_trip/2 accepted`, `false mutation rejected`, and `digits(Q, Q) certificate rejected`, then `Result: 9 passed, 6 skipped`.

## Release ledger

The release ledger was not refreshed. This note does not report ledger counts.
