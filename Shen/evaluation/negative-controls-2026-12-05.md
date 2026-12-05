# Original-law negative controls

Fresh host and native checker runs from an isolated export of `7722d4f0`
used the original reference capture on each pin, changing only the proof
payload and omitting Lean-only renderer annotations as in
`replay_original_laws.py`.

Evidence directory in the Linux validation container:
`/tmp/lynx-fresh-parity.BG1csg`. Both native checkers were rebuilt with
`python3 Shen/scripts/runner.py build-checker`. Reports, exact request
transport, certificates, and checker logs are retained beneath
`control-27` and `control-29`.

| Original law | Certificate | OTP 27 host/native | OTP 29 host/native |
|---|---|---|---|
| `Elixir.FailedProofTest.laws.false_is_true/0` | `(normalize)` | Rejected: certificate does not prove theorem | Same |
| `Elixir.InvalidProofTest.laws.true_is_true/0` | `(normalize` | Rejected: syntax error | Same |
| `Elixir.DeadlockTest.laws.receives_reply/0` | `(normalize)` | Rejected: required JSON field absent | Same |

The false-law and malformed-certificate controls produce the expected
rejections. The deadlock control is still unresolved: missing JSON
support is not evidence of deadlock checking. The failed-translation
control also remains unresolved. The ledger now checks matching rejection
receipts for the false-law and malformed-certificate controls; each is
`negative_control_verified` on both pins. These reports do not change the
positive-law counts. The reference captures were previously generated;
the checker executions and native builds were fresh.
