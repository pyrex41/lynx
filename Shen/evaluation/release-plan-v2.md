# Shen standalone release plan v2

Status: working plan, revised 2026-12-05. Supersedes the single-bar
"zero unexplained gaps" definition in `goal.md` for scheduling, while keeping
full parity as the follow-on milestone.

## Why this revision

`goal.md` set one bar: close the 109-law ledger completely. That bar is
correct for a drop-in Lean replacement, but it lets the long tail of
program-verification and concurrency laws block the two gates that actually
make a verifier trustworthy. The 358-case corpus and the host/native agreement
are regression evidence; they are not parity and not soundness.

This plan splits the release into two tiers so the trust work can proceed in
parallel with coverage:

**R1 - Sound Standalone Release (SSR).** A Lean-free, native, reproducible
checker with checked soundness for every production rule it enables, plus a
*measured* parity floor. Every uncovered original law is listed with a reason
code and an owner. R1 is shippable.

**R2 - Full Parity.** All 109 original laws plus the concurrency families.
R2 is the drop-in replacement tier and is tracked, not a blocker for R1.

The parity floor is not a hand-wave: it is a number produced by the ledger and
published with the release. A user can see exactly which laws are covered and
why the rest are not.

## Gates

G0 **Denominator.** A fresh ledger on the release commit, both pins, with one
row per original law and a reason code for every non-verified row. The
`original_laws.exs` inventory is the authority; a missing law or an empty test
group fails the gate.

G1 **Trust.** Split, because the original wording set a bar no release could meet
soon and so could never be either passed or honestly failed.

- **G1a (R1, achievable).** A complete, machine-checked *inventory* of every
  production-enabled rule and path, with every link classified `trusted` or
  `open`, and an executable check that the published floor uses only `trusted`
  links. `Shen/evaluation/trust-card.md` with `check_trust_card.py` and
  `check_verified_forms.py` implements this. It is an enumeration plus an
  executable guard, not a soundness proof, and must say so.
- **G1b (R2, not yet started).** A mechanically checked preservation theorem for
  every production-enabled rule and path, composed from request decoding to
  reported verdict, with experimental rules out of production admission. Hashes
  and host/native agreement are release checks, not substitutes.

No acceptance claim may exceed G1a until G1b exists. Concretely, R1 may claim
"the published floor depends only on links this inventory characterises", and
may not claim "an accepted certificate implies the law".

G2 **Reproducibility.** Clean Lean-free runs of the host checker and the
native checker on both pins, from a fresh archive, with the translator,
Shen/JIT, Yggdrasil, and native build chain pinned. The eval-free native
manifest is checked, not assumed.

G3 **Parity floor.** Every law the ledger marks `verified` passes on both pins
where the API exists; SVBench and concurrency laws are explicit, reason-coded
exclusions until their gates land. The floor is whatever the ledger measures,
published with the release; it is not a target. Measured now: **39/109** on OTP
29. The earlier 73 was an aspiration that assumed the remaining laws failed on
proof authorship; the expressiveness probes show at least some fail on checker
capability instead, so 73 is not assumed. The ceiling becomes a number when
`Shen/evaluation/wave-notes/r1-triage.md` classifies every remaining law.

G4 **Upstream.** README, bootstrap, acceptance commands, CI-equivalent runs,
benchmarks, and the ledger/plan links are ready for an upstream PR.

## Parity floor

In scope for R1:

| Block | Laws | Notes |
| --- | ---: | --- |
| Calendar / ISO | 9 | date/era/leap/fraction/week arithmetic |
| Range | 3 | bezout, split, shift |
| Integer | 2 | gcd characterization, popcount |
| Float | 2 | exact ratios, decimal rounding |
| Decimal | 3 | translation-missing first |
| Encoders / data | 6 | array, Base64, hex, JSON, gb_trees, shuffle |
| Bloom filter | 4 | invariants + partial-fixpoint termination |
| Server / workers | 2 | deterministic scheduling laws |
| Already reproducible | 39 | measured, replay-only baseline; see the finding below |

Out of scope for R1, tracked for R2:

| Block | Laws | Blocker |
| --- | ---: | --- |
| SVBench | 27 | program invariants; strongest-model lane |
| Task | 5 | concurrency request-to-verdict gate |
| Self-kill | 4 | concurrency request-to-verdict gate |
| OTP 27 API absences | 5 | documented verified absence |
| OTP 27 translation-missing | 10 | frontend gaps |

Target after R1: at least the 39-law reproducible baseline plus every law an
existing rule can prove; **73 is aspirational, not assumed**. The floor is set
by expressiveness triage, not by hope.

### Ceiling: measured, not assumed

`Shen/evaluation/triage-29.json` classifies every one of the 74 unverified rows,
each with a probe command and the checker's own blocked message. The result:

| Class | Rows | Meaning |
| --- | ---: | --- |
| `provable-now` | 0 | Not one law is closable with an existing certificate form |
| `needs-rule` | 31 | Blocked on six named engine capabilities |
| `out-of-scope-r2` | 36 | 27 SVBench + 9 concurrency, per the tables above |
| `negative-control-pending` | 3 | Rejections owed, not acceptances |
| `translation-missing` | 2 | Frontend gaps |

Ranked by laws blocked: undecidable earlier clause pattern (15), symbolic
predicate refinement (7), symbolic numeric cases (4), symbolic term order (2),
concurrency admission (2), float-segment refinement (1), undetermined (2).

The zero is the important number. The gap between 39 and 73 is not proof
authoring that cheap lanes could grind out; it is six capabilities in the
evaluator, and each one changes what the checker accepts. That puts them behind
G1b, not in a certificate lane. R1 therefore ships 39 with this ceiling
published, and the next release tier is engine work with its own soundness
argument.

### Finding: the ledger was not reproducible

Wave 1 made the OTP 29 ledger reproducible for the first time and exposed
three defects that made the earlier "38" hard to defend:

1. The certificate map lived only in a container temp directory and had drifted
   from the committed `Shen/proofs/` files. A clean replay of that map proved 28
   laws, not 38.
2. Replaying the committed certificate files instead proves **39** laws on host
   and native: the 28 plus ten laws the stale map had wrong plus `ackermann04`,
   which was never counted. That 39 is the reproducible baseline.
3. The checker has no failure diagnostic. A rejected certificate produces one
   generic string, so authoring a proof is blind. This, not law difficulty, is
   the current throughput limit.

The first two are now a G0 obligation: the map is generated from committed
content and a guard fails if it drifts. The third is lane D and belongs to the
trust workstream, because cheap parity work is not economic until it exists.

## Trust workstream (critical path)

Build in the order the verifier runs:

1. **Decode and bind.** Inert certificate/request decoding, exact binding to
   the translated law, no alias between a checked term and an unchecked one.
2. **Scoped rules.** Every production rule has a preservation theorem or is
   disabled. Rule changes go through a shared-rule review; a lane may not add
   a production rule on its own.
3. **Runtime model.** The Lean-free native execution path corresponds to the
   modeled Erlang semantics used by the laws. The optimized JIT word-copy
   concatenation path is either proved or excluded from production admission.
4. **Concurrency.** `reaches:` needs a checked legal schedule; `expects:` needs
   every legal run under the same termination and exception semantics. Self-kill
   first, then two-worker receive orders and a send mutation, then positive
   timers after the clamped-remaining-time question is settled. Generic
   reductions stay disabled until their preservation theorems and executable
   audits exist.
5. **Composition.** `accepted(request) -> law holds under the runtime model`,
   with the trusted base listed explicitly: shared translator, Shen
   compiler/runtime, Yggdrasil/native build chain, and any remaining kernel
   assumptions.

The theorem statement and the current trusted-base list are owned by the lead
and reviewed with Sol/Neon before any rule is enabled.

## Lane protocol

Every lane gets:

- exactly one obligation and one non-goal;
- a runnable acceptance command that prints accepted/rejected or a theorem
  audit, not a narrative;
- an isolated worktree from the current release commit;
- a model assignment and an escalation rule;
- a report: commits, fresh output, remaining obligation, next command.

Model routing:

- **Cheap/fast** (`claude-haiku-5-5#low`, `deepseek-v4.1-flash#high`,
  `gpt-6-luna`): ledger mechanics, triage, small arithmetic/data-structure
  proofs, acceptance scripts, audits.
- **Mid** (`deepseek-v4.1-flash#max`, `qwen3.8-flash`): multi-file proofs,
  foundation integration, frontend gaps.
- **Strong** (`gpt-6.2-sol`, `claude-sonnet-5-5`, `gpt-6.2-astra`): SVBench,
  concurrency correspondence, shared inference rules, soundness composition.

Escalation: two failed attempts on a cheap lane escalates to the next tier; a
lane that needs a new production rule stops and records the exact rule
obligation for shared review. Cheap models are allowed to fail fast and
cheaply; they are not allowed to weaken an acceptance command.

Wave cadence: 4-6 lanes per wave, integrate sequentially, re-run each lane's
acceptance on the integrated tree, refresh the ledger every wave, and publish
the new reason-coded count.

## Wave 1

| Lane | Obligation | Acceptance | Model |
| --- | --- | --- | --- |
| W0 | Refresh the ledger on the current release commit; publish exact count and reason codes | `replay_original_laws.py` + `check_original_laws.py` on both pins | lead |
| W1 | Triage and close the cheapest Calendar/ISO law | new probe + ledger row verified | cheap |
| W2 | Triage and close the cheapest Range/Integer/Float law | new probe + ledger row verified | cheap |
| W3 | Triage and close the cheapest encoder/array law | new probe + ledger row verified | cheap |
| W4 | Write the production trust card: theorem, trusted base, gaps | reviewed document, no rule changes | cheap |
| W5 | Audit the hex/Base64, calendar radix, and array foundations; name the next lemma | written obligation cards with exact commands | cheap |
| W6 | Add an opt-in checker explanation trace that names the failing form and subgoal, with verdicts unchanged | done: `LYNX_SHEN_EXPLAIN=1`, `r1-lane-d.md` | cheap |
| W7 | Classify every remaining law with an expressiveness reason code | done: `triage-29.json`, `r1-triage.md`; 0 provable-now, 31 needs-rule | cheap |

The lead owns W0, integration, the ledger, and any shared-rule change. W6 lands
before W1-W3 scale, because certificate authoring without a failure diagnostic
is guesswork; W7 sets the real parity floor.

## Definition of done

R1 is done when:

- G0-G4 print clean on the release commit;
- the parity floor is measured and every uncovered law has a reason code and an
  owner, and the ceiling analysis is published with it;
- G1a holds: every production-enabled link is classified, and the published
  floor uses only links the inventory characterises;
- a fresh Lean-free host and native run on both pins reproduces the ledger;
- the upstream PR is ready.

R1 does **not** claim that an accepted certificate implies the law. That is
G1b. R1 claims a measured floor whose proofs depend only on characterisable
links. Writing the stronger claim into the definition of done would make the
gate unpassable and invite someone to quietly lower it later.

R2 is done when the ledger has zero unexplained gaps, including SVBench and
concurrency, **and** G1b holds.
