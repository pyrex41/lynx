# R1 wave 1

Wave 1 of `Shen/evaluation/release-plan-v2.md`. Base commit `404e169f`.

This note records assignments only. It does not claim any lane is accepted,
and it does not report ledger counts. A lane is accepted only when its
command prints the acceptance below on the integrated tree.

## Environment

- Repository: `/Users/reuben/projects/lynx-shen-backend`
- Validation container: `lynx-shen-otp29` (OTP 29.1.2, Elixir 1.20.4)
- Shen/JIT host in the container:
  `/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit`
- Run a tree in the container by archiving HEAD:
  `git archive --format=tar HEAD | docker exec -i lynx-shen-otp29 tar -xf - -C /tmp/<lane>`
  then `docker exec -w /tmp/<lane> -e LYNX_SHEN_HOST=... lynx-shen-otp29 ...`

## Lanes

| Lane | Worktree | Obligation | Acceptance | Model |
| --- | --- | --- | --- | --- |
| A | `/private/tmp/lynx-r1-a-ledger` | Make the OTP 29 ledger reproducible and publish the reason-coded count | `refresh-29` prints a ledger whose rows equal the certificate map and whose counts sum to 113 | gpt-6-luna |
| B | `/private/tmp/lynx-r1-b-trust` | Write the production trust card: every dispatchable certificate rule and every production-enabled runtime fact, with its proof status | `trust-card.md` names every `sk.rule` certificate form and every `Lynx.Term` audit front; each row points at a theorem or is marked open | claude-haiku-5-5 |
| C | `/private/tmp/lynx-r1-c-bloom` | Close the four Bloom filter laws with certificates and a rejection probe | probe prints the original law accepted and a false mutation rejected | deepseek-v4.1-flash-free (capped; relaunch pending) |
| D | `/private/tmp/lynx-r1-d-explain` | Add an opt-in checker trace that names the failing certificate form and subgoal | flag off is byte-identical; flag on prints the failing step | claude-haiku-5-5 |

## Outcome

Base `404e169f`, integrated release commit after this wave: see the commit that
adds this section.

| Lane | Result | Commit |
| --- | --- | --- |
| A | Reproducible ledger; **39 verified**, reason codes sum to 113. The stale map was the fault, not the laws. | `f629c040` |
| B | Trust card: 137 dispatchable certificate forms, **129 trusted / 8 open / 0 checked**; fails if it drifts from `kernel.shen`. | `9c54eedf` |
| C | Not started. The free-model cap blocked the first attempt, and the wave finding made blind certificate authoring uneconomical. Reopens after W7. | none |
| D | Opt-in `LYNX_SHEN_EXPLAIN=1` trace; flag off is byte-identical, flag on names the failing law, form, and (where instrumented) the blocked evaluation. | `0617ad95` |

The 8 open forms are `and-elim`, `cases-erlang-exact-equality`,
`cases-erlang-order`, `cases-integer-relation`, `erlang-order-le-trans`,
`erlang-order-swap`, `exists-pair-evaluate`, and `use-combined-measure`. No Lean
theorem names `kernel.shen` or `sk.rule`, so the sequent model does not yet
cover the shipped checker; the trust card states this rather than hiding it.

## Findings

Lane A's clean replay showed 28, not 38. The cause was a stale certificate map,
not failing laws: replaying the committed `Shen/proofs/` files proves 39. The
map is now generated from committed content, with a guard that fails if an
emitted certificate does not byte-match a committed file.

Reconstructing the ledger exposed a second class of defect: a law can be
dropped for lack of a *committed home* even though its proof is good. The queue
split certificate existed only in a temp map, replayed verified, and is now
committed to `Shen/proofs/queue_split.sexp`. Discarding a law for missing
provenance is only correct when the proof itself cannot be recovered.

Lane D removed the throughput limit but also showed its size: the checker now
names the failing form and, at two instrumented points, the blocked
evaluation. It does not yet name the blocked subterm for every clause. That is
enough to make W7 possible and not enough to make certificate authoring cheap
by itself.

## Finding after lane A's first result

Lane A's clean replay showed 28, not 38. The cause is a stale certificate map,
not failing laws: replaying the committed `Shen/proofs/` files proves 39,
including all ten laws the stale map mis-stated plus `ackermann04`, which was
never counted. The map is now generated from committed content. The checker's
lack of a failure diagnostic is recorded as lane D because it is the current
throughput limit for certificate work.

`Shen/evaluation/wave-notes/r1-expressiveness.md` records the first triage: the
two mechanical-looking Calendar/ISO laws do not fail on proof difficulty, they
fail because a case split refines a symbolic value but derives nothing from the
refinement.

## Rules for every lane

- Never weaken a `requires:` or `expects:` to obtain acceptance. If the law
  does not hold, stop and report.
- Do not change `Shen/shen/` unless the lane owns a rule change. Lanes B and C
  must not change it at all.
- Do not add `Co-authored-by:`. Use `Assisted-by: <model>`.
- Each lane commits in its own worktree and reports the commit SHA, the exact
  command, and the exact output. It does not push.
- Two failed approaches on a cheap lane stop the lane and escalate with the
  failing certificate and the checker output.
