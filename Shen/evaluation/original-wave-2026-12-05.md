# Original-law replay checkpoint

The eight certificate mappings in `original-wave-2026-12-05.json` refer
to files under `Shen/proofs`. They passed exact reference replay on both
host and native checkers, except shuffle which is available only on OTP 29.
The reference is `c17d7f8dffcd1dba5baf62c1262352f0383d1796`.

Integrated reports and complete ledgers are retained in the validation
container at `/tmp/lynx-ledger-refresh.jVTfPV/integrated-{27,29}` and
`integrated-ledger-{27,29}.json`.

| Status | OTP 27 | OTP 29 |
|---|---:|---:|
| Verified positive laws | 32 | 36 |
| Host original verdict missing | 62 | 69 |
| Reference translation missing | 15 | 4 |
| Verified negative controls | 2 | 2 |
| Pending negative controls | 2 | 2 |

The denominator is 109 positive laws and four controls on each pin.
Direct runtime inspection showed `rand:shuffle/1` and
`rand:shuffle_s/2` absent on OTP 27.3.4.1 and available on OTP 29.1.2.
The ledger now classifies these two laws and three unavailable Integer
API laws using `runtime_availability.exs`. The failed translation control
also has a frontend rejection receipt. The classified ledger files
are `classified-ledger-{27,29}.json` in the same validation directory.
The updated counts are 5 API absences and 10 missing translations on
OTP 27, with 3 verified and 1 pending negative control on each pin.
The OTP 29 short shuffle false mutation was rejected by both checkers.

Calendar time roundtrips, February bounds for negative years, fractional
time bounds, decimal rounding and Ackermann04 remain unverified.
