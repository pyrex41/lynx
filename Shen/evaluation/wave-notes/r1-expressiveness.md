# R1 expressiveness findings

Seed for W7 triage. These are probe results on OTP 29.1.2, not release
claims. They exist to replace guessing with reason codes.

## Method

A law is probed with the production checker by building the same `law`
declaration in a temporary `mix run` file with `use Lynx.Case, backend: :shen`
and a candidate certificate. A scout law is a throwaway variant used to
isolate one subterm. A scout never replaces the real law.

## Finding 1: tuple shape does not survive a symbolic call

- `is_tuple({1, 2, 3})` with `(normalize)` verifies.
- `is_tuple(Calendar.ISO.date_from_iso_days(0))` is rejected, even though the
  call is on a literal `0` and the translated definition returns a tuple on
  every path.
- `is_tuple(Calendar.ISO.date_from_iso_days(days))` under
  `cases-integer` / `cases-integer-bound` / `cases-integer-sign` combinations
  is rejected.

The translated `date_from_iso_days` computes `days - 60`, branches on
`>= 0`, then uses `div` and `*` on symbolic values. The evaluator needs a
fully concrete result before `is_tuple` can be decided, so a stuck field
blocks a property that depends only on the result's shape.

This is one engine capability: propagate the shape of a `def` result through
symbolic evaluation, or let `is_tuple` use the definition's return sites. It
is not a certificate-authoring problem and no certificate shape fixes it.

Consequence: `date_from_iso_days_total/1` is `needs-rule`, not `provable-now`.

## Finding 2: symbolic linear arithmetic is not normalized

`era_year(Calendar.ISO.year_of_era(year)) === year` with
`requires: valid_year(year)` is rejected under every combination tried of
`cases-integer`, `cases-integer-sign`, `cases-integer-bound`, `normalize`,
`evaluate-known`, and `normalize-return`.

The remaining obligation is `1 - (1 - year) === year` on a symbolic integer.
It is the same class as Finding 1: an operation on a symbolic value that has
a complete answer (here, linear arithmetic) is left stuck.

Consequence: `year_of_era_roundtrips/1` is `needs-rule` until the arithmetic
engine normalizes this form or a certificate form supplies the linear fact.

## Why this matters

Both laws have 8 and 9 line Lean proofs and look mechanical. They are blocked
by two specific engine gaps, not by proof difficulty. If W7 finds this pattern
across the tail, the parity floor is set by a small number of engine
capabilities, and adding them is worth more than any number of certificate
lanes. That is the opposite of the original plan's assumption and is why the
floor is now measured, not targeted.

## Reproduce

The probes are throwaway; the commands are the standard lane recipe:

```
git archive --format=tar HEAD | docker exec -i lynx-shen-otp29 tar -xf - -C /tmp/lane-probe
docker exec -w /tmp/lane-probe -e LYNX_SHEN_HOST=/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit lynx-shen-otp29 ...
```

The scout that shows the split is `is_tuple({1,2,3})` accepted versus
`is_tuple(Calendar.ISO.date_from_iso_days(0))` rejected under the same
`(normalize)` certificate.
