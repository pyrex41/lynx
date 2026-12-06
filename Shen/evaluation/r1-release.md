# R1 release record

Status of `Shen/evaluation/release-plan-v2.md` gates on the `shen-backend`
release commit. Every number here comes from a clean archive of that commit,
not from a working tree and not from a cached run.

## Parity floor

**39 of 109 original laws verify on OTP 29.1.2 / Elixir 1.20.4**, replayed on
the Shen/JIT host and on the Yggdrasil-shaken native checker.

The ledger's 113 rows resolve as:

| Status | Rows | Meaning |
| --- | ---: | --- |
| `verified` | 39 | Certificate accepted by host and native, translation matches the reference capture |
| `host_original_verdict_missing` | 69 | No committed certificate for this law yet; see `triage-29.json` |
| `negative_control_verified` | 3 | A false law, a malformed certificate, and an untranslatable program are all rejected |
| `negative_control_pending` | 1 | `DeadlockTest.receives_reply`; needs deadlock semantics, tracked for R2 |
| `reference_translation_missing` | 1 | `Float.reduce_to_ratio/3` is untranslated |

Sum: 113.

The 39 is not a sample of a larger working set. `Shen/evaluation/triage-29.json`
probes all 74 unverified rows, and **none is closable with an existing
certificate form**. The remaining gap is six evaluator capabilities, listed by
laws blocked:

1. decide an earlier symbolic clause pattern — 15
2. refine a symbolic predicate — 7
3. symbolic numeric cases — 4
4. symbolic term order — 2
5. concurrency admission — 2
6. float-segment refinement — 1

That is engine work, not proof authoring, and each change alters what the
checker accepts. It belongs behind the trust gate (G1b), not in a certificate
lane.

## Gates

**G0 Ledger.** `Shen/evaluation/ledger-29.json`, produced by
`Shen/evaluation/refresh_ledger.sh --otp 29` from a clean archive. The
certificate map is generated from committed sources by
`derive_certificates.py`, which fails if an emitted certificate does not
byte-match a committed proof file.

**G1a Trust inventory.** `Shen/evaluation/trust-card.md` enumerates all 137
dispatchable certificate forms: 129 `trusted`, 8 `open`, 0 `checked`.
`check_trust_card.py` fails if the card drifts from `kernel.shen`.
`check_verified_forms.py` closes the loop on the floor: all 39 verified
certificates together use 89 of the 124 distinct certificate forms, and **none
of the 8 open forms**. The published floor therefore depends only on links the
inventory characterises.

G1b, a mechanically checked preservation theorem for the production path, is
**not claimed** and is not part of R1.

**G2 Reproducibility.** A clean `git archive` of the release commit, in a
container, reproduces the ledger: same 113 rows, same counts, same per-law
statuses. Host and native agree on every verified row. Whenever `Shen/shen/*`
changes, `check_original_laws.py` rejects stale evidence by hash, so the ledger
cannot silently outlive the checker it describes.

**G3 Parity floor.** Published above. The floor is measured, not targeted. The
earlier 73 was an aspiration that assumed the missing laws failed on proof
authoring; the triage shows they do not.

**G4 Upstream.** Not started.

## What R1 claims

- The published 39-law floor depends only on checker links that the trust card
  characterises, and its certificates are reproduced from committed sources.
- The checker rejects the three negative controls, so acceptance is not
  vacuous.
- Every unverified law has a reason code, an owner, and a measured blocker.

## What R1 does not claim

- That an accepted certificate implies the law. That is G1b.
- That 39 is a ceiling. It is a floor; six capabilities are known to raise it.
- Parity with Lean. The Lean checker remains the reference implementation.

## Reproduce

```sh
git archive --format=tar <release-commit> | docker exec -i lynx-shen-otp29 tar -xf - -C /tmp/r1-release
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/r1-release && LYNX_SHEN_HOST=<shen-jit> LYNX_SHEN_YGGDRASIL=<yggdrasil> python3 Shen/scripts/runner.py build-checker'
docker exec lynx-shen-otp29 sh -lc 'cd /tmp/r1-release && LYNX_SHEN_HOST=<shen-jit> LYNX_SHEN_CHECKER=/tmp/r1-release/Shen/build/checker/lynx-shen-checker LYNX_EVIDENCE_ROOT=/tmp/r1-evidence Shen/evaluation/refresh_ledger.sh --otp 29'
```

Then `python3 Shen/evaluation/check_trust_card.py` and
`python3 Shen/evaluation/check_verified_forms.py` on the checkout.
