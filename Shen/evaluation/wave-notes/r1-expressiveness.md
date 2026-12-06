# R1 expressiveness findings

Seed for W7 triage. These are probe results on OTP 29.1.2, not release
claims. They exist to replace guessing with reason codes.

## Method

A law is probed with the production checker by building the same `law`
declaration in a temporary `mix run` file with `use Lynx.Case, backend: :shen`
and a candidate certificate. A scout law is a throwaway variant used to
isolate one subterm. A scout never replaces the real law.

**Correction.** An earlier version of this note claimed the checker rejects
`is_tuple(Calendar.ISO.date_from_iso_days(0))`, i.e. on a *literal* argument.
That was wrong: the probe harness passed a certificate path where the law
reader expected inline text, so every case failed at load and the failures
looked like proof rejections. With a correct harness the concrete-argument
cases verify. The corrected matrix is below, and it changes the conclusion.

## The corrected matrix

| Probe | Certificate | Result |
| --- | --- | --- |
| `is_tuple({1, 2, 3})` | `(normalize)` | verified |
| `is_tuple(pair(1))` (local def, literal arg) | `(normalize)` | verified |
| `is_tuple(triple(0))` (local def, literal arg) | `(normalize)` | verified |
| `is_tuple(tagged(1))` (destructuring an inner call) | `(normalize)` | verified |
| `is_tuple(Calendar.ISO.date_from_iso_days(0))` | `(normalize)` | verified |
| `era_year(Calendar.ISO.year_of_era(2000)) === 2000` | `(normalize)` | verified |
| `(1 - (1 - 3)) === 3` | `(normalize)` | verified |
| `is_tuple(triple(days))` | `(normalize)` | rejected |
| `is_tuple(triple(days))` | `(cases-integer "days" (normalize) (vacuous))` | rejected |
| `is_tuple(Calendar.ISO.date_from_iso_days(days))` | `(normalize)` | rejected |
| `era_year(Calendar.ISO.year_of_era(y)) === y` | `(cases-integer "y" (normalize) (vacuous))` | rejected |
| `1 - (1 - y) === y` | `(cases-integer "y" (normalize) (vacuous))` | rejected |

So the split is not concrete-vs-computed. It is **concrete argument vs
symbolic argument**. The evaluator reduces a call fully when its arguments are
literals, including through a local def that destructures another call. It
cannot reach the same conclusion once the argument is symbolic.

## Finding: a case split does not make a symbolic value decidable

Both `date_from_iso_days_total/1` and `year_of_era_roundtrips/1` are stated
under `requires: is_integer(x)`, so their obligation is symbolic. The available
splitting forms (`cases-integer`, `cases-integer-bound`,
`cases-integer-sign`) refine a value's *sign and bounds*, not its identity:

- `is_tuple(f(days))` needs the shape of `f`'s result on each branch of `f`,
  and after the split `days` is still unknown, so no branch is reachable.
- `1 - (1 - y) === y` is linear arithmetic that holds for every integer, and
  after the split `y` is still an opaque integer, so the normalizer has nothing
  concrete to fold.

These are one capability: after a case split, derive consequences of the
refinement rather than only record it. Either a shape/return-site rule for a
symbolic call, or linear normalization over a symbolic integer, would unblock
both laws. Neither is a certificate-authoring problem; no certificate shape
fixes it.

The claim is not only inferred from the matrix. Lane D's opt-in trace shows the
evaluator's own blocked verdict for a neighbouring failure: on the
non-integer branch of `cases-integer` it reports `evaluated=[blocked addition
requires a known numeric case]`. The engine arrives at the same class of
obstruction and discards it; making it observable is what lane D fixed. For the
era law the trace currently stops at the law and the certificate form, so the
specific blocked subterm there is not yet named.

Consequences:

- `date_from_iso_days_total/1` is `needs-rule`, not `provable-now`.
- `year_of_era_roundtrips/1` is `needs-rule`, same reason.

## What the recovery certificate proves

A law is only blocked if it is stated symbolically. The queue split law, which
was dropped for lack of a committed certificate, replays `verified` on host and
native once the certificate is restored from the wave's generated map. So the
tail is not uniformly blocked; it needs per-law reason codes, which is exactly
W7's job.

## Why this matters

These laws have 8- and 9-line Lean proofs and look mechanical. They are blocked
by one engine capability, not by proof difficulty. If W7 finds this pattern
across the tail, the parity floor is set by a small number of engine
capabilities, and adding them is worth more than any number of certificate
lanes. That is the opposite of the original plan's assumption and is why the
floor is measured, not targeted.

## Reproduce

```
git archive --format=tar HEAD | docker exec -i lynx-shen-otp29 tar -xf - -C /tmp/lane-probe
docker exec -w /tmp/lane-probe -e LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit lynx-shen-otp29 ...
```

The decisive pair is `is_tuple(triple(0))` accepted and `is_tuple(triple(days))`
rejected under the same `(normalize)` certificate.
