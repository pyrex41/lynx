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

## Finding after lane A's first result

Lane A's clean replay showed 28, not 38. The cause is a stale certificate map,
not failing laws: replaying the committed `Shen/proofs/` files proves 39,
including all ten laws the stale map mis-stated plus `ackermann04`, which was
never counted. The map is now generated from committed content. The checker's
lack of a failure diagnostic is recorded as lane D because it is the current
throughput limit for certificate work.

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
