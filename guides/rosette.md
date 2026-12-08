# Rosette Bounded Falsifier & Verifier

Lynx includes an optional [Rosette](https://emina.github.io/rosette/)-backed symbolic evaluator (`rosette/falsifier.rkt` and `rosette/concurrent.rkt`) that runs directly on the same JSON IR Lynx sends to Lean.

Its primary goal is a **fast developer inner loop**: when you are writing laws in Elixir or Erlang, you can check them with Rosette in seconds to catch bugs in your code or your `requires:`/`ensures:` specifications **before** spending time writing Lean proofs.

```text
Write Elixir/Erlang laws
        │
        ▼
LYNX_ROSETTE=only mix test --only laws
        │
        ├── FAIL (counterexample) ──► Fix law or code (seconds)
        │
        └── PASS (bounded) ─────────► Write ~LEAN proof & verify in Lean
```

---

## Prerequisites

Rosette is optional and only needed when you opt into `LYNX_ROSETTE` or `Lynx.falsify/3`.

1. Install [Racket](https://racket-lang.org).
2. Install the Rosette package:

```console
raco pkg install rosette
```

---

## Usage

### 1. Fast inner loop (Rosette only, skipping Lean)

Run Rosette without building or invoking Lean:

```console
LYNX_ROSETTE=only mix test --only laws
```

For per-law status output:

```console
LYNX_ROSETTE=only:verbose mix test --only laws
```

Because `proof:` in `Lynx.Case` defaults to `rfl`, you can draft laws without writing Lean proofs yet and iterate quickly with `LYNX_ROSETTE=only`:

```elixir
laws "my_module" do
  law non_negative(x),
    requires: is_integer(x),
    ensures: MyModule.square(x) >= 0
end
```

### 2. Pre-check before Lean verification

Run Rosette first, and only proceed to Lean if no counterexample is found:

```console
LYNX_ROSETTE=1 mix test --only laws
# or
LYNX_ROSETTE=verbose mix test --only laws
```

### 3. Programmatic API (`Lynx.falsify/3` and `Lynx.verify/3`)

```elixir
# Run Rosette only (raises on counterexample, skips Lean):
Lynx.falsify(MyModule, laws, timeout: 30, max_combos: 100)

# Run Rosette as a pre-check before Lean (or `:only` to skip Lean):
Lynx.verify(MyModule, laws, rosette: true)
Lynx.verify(MyModule, laws, rosette: :only)
```

---

## Examples

### 1. Catching a real Elixir stdlib bug (`examples/elixir/range.exs`)

Running Rosette against `examples/elixir/range.exs` on Elixir 1.19.2 immediately catches a negative-GCD bug in `Integer.extended_gcd(0, -1)` without invoking Lean:

```console
LYNX_ROSETTE=only:verbose mix run examples/elixir/range.exs
```

```text
Rosette found a counterexample:
  Elixir.RangeProofsTest._laws.extended_gcd_obeys_bezout: left = 0, right = -1 -- law extended_gcd_obeys_bezout/2 ensures returned false (confirmed on BEAM; repro: `RangeProofsTest.extended_gcd_obeys_bezout(0, -1)`)
```

### 2. Full SMT proof for integer & bitwise laws (`PROVED (SMT)`)

When `requires:` constrains every parameter to unbounded integers/booleans and every path terminates without hitting a bound, Z3 proves the law for **all** mathematical integers:

```elixir
defmodule BitwiseLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case
  import Bitwise

  laws "masking" do
    law mask_is_byte(x),
      requires: is_integer(x),
      ensures: band(x, 255) >= 0 and band(x, 255) <= 255
  end
end
```

```text
Rosette proved by SMT: Elixir.BitwiseLawsTest._laws.mask_is_byte: all inputs verified (1 paths)
```

### 3. Catching a vacuous precondition (`VACUOUS`)

If you accidentally write contradictory guards in `requires:`, Rosette warns instead of silently passing:

```elixir
law impossible_range(x),
  requires: is_integer(x) and x > 5 and x < 3,
  ensures: x == x
```

```text
Rosette vacuous (requires never satisfied): Elixir.Example._laws.impossible_range: requires is unsatisfiable (law holds vacuously)
```

### 4. Finding a symbolic byte counterexample in binaries

```elixir
law no_magic_byte(b),
  requires: is_binary(b),
  ensures: b != <<42>>
```

```text
Rosette found a counterexample:
  Elixir.Example._laws.no_magic_byte: b = <<42>> -- ensures returned false
```

### 5. Detecting a concurrent message-order race

```elixir
law first_message_is_a,
  ensures:
    (
      me = self()
      spawn(fn -> send(me, :a) end)
      spawn(fn -> send(me, :b) end)
      receive do
        msg -> msg == :a
      end
    )
```

```text
Rosette found a counterexample:
  Elixir.Example._laws.first_message_is_a: ensures returned false [schedule: spawn #PID<0.1.0> -> spawn #PID<0.2.0> -> #PID<0.2.0> ! #PID<0.0.0>: :b]
```

---

## Output & Statuses

Each law reports one of six statuses:

- `PROVED (SMT)` — All parameters were strictly constrained to unbounded integers/booleans (or 0 parameters), every path terminated without hitting bounds or unmodelled constructs, and Z3 proved `unsat` for all inputs.
- `PASS (bounded)` — Every modelled path within the configured shape/recursion bounds satisfied the law (or, for `reaches:`, a witnessing schedule/input was found).
- `FAIL (counterexample)` — A concrete counterexample was found (and confirmed directly on the BEAM when the compiled module is available, with a copy-pasteable reproduction call).
- `VACUOUS` — `requires:` was never satisfied (`unsat` for unbounded integer/boolean laws, or no shape within bounds satisfied it), warning that the law holds vacuously.
- `PARTIAL` — No counterexample was found, but some paths hit an unmodelled construct or a search bound.
- `SKIP` — The law could not be checked.

Example counterexample output (including a real Elixir 1.19.2 stdlib bug caught in `examples/elixir/range.exs`):

```text
Rosette found a counterexample:
  Elixir.RangeProofsTest._laws.extended_gcd_obeys_bezout: left = 0, right = -1 -- ensures returned false
  Erlang.sample._laws.needle: x = 123456 -- returned false
  Erlang.bin_sample._laws.bin_needle: b = <<42>> -- returned false
  Erlang.race_sample._laws.first_is_a: returned false [schedule: spawn #PID<0.1.0> -> spawn #PID<0.2.0> -> #PID<0.2.0> ! #PID<0.0.0>: :b]
```

Anything Rosette does not model ends that path as `not modelled` (`PARTIAL`/`SKIP`) and **never** produces a false `FAIL`.

---

## What Is Modelled

- **Purities**: `pure`, `apply` (higher-order functions & closures), `sequential`, and `concurrent`, for both `ensures:` and `reaches:` laws.
- **Hybrid BEAM + SMT**: Runs a fast concrete boundary pre-pass on the BEAM before invoking Rosette, and confirms Rosette counterexamples directly on the BEAM with a copy-pasteable repro call.
- **Persistent Racket worker**: `Lynx.Rosette.Server` keeps a single warm `racket rosette/falsifier.rkt --server` process across `laws` blocks (disable with `LYNX_ROSETTE_SERVER=0`).
- **`requires:`-guided shapes**: Statically infers parameter types (`is_integer`, `is_boolean`, `is_binary`, `is_list`, `is_tuple`, `is_map`, `is_atom`) and struct shapes from `requires:` to avoid wasted combinations and explore deeper shapes.
- **Bitwise & binary ops**: Supports byte-aligned `bitstring_pattern` matching, byte-aligned `bitstring_constructor`, and bitwise operators (`band`, `bor`, `bxor`, `bnot`, `bsl`, `bsr`).
- **Data types**:
  - Symbolic integers and booleans (backed by Z3 via Rosette)
  - Atoms, lists, tuples, maps, and struct-aware shapes (extracted from `requires:`/`ensures:` map patterns)
  - Byte-aligned symbolic binaries (`<<b1, b2, ...>>` with `0 <= b <= 255`), `is_binary/1`, `is_bitstring/1`, `byte_size/1`, `bit_size/1`, `binary_to_list/1`, `list_to_binary/1`, `iolist_to_binary/1`, `binary_part/3`
- **Sequential state**: `self/0`, `make_ref/0`, `is_pid/1`, `is_reference/1`, and the process dictionary (`get/0,1`, `put/2`, `erase/0,1`), backtracked cleanly across symbolic forks.
- **Bounded concurrency**: `spawn/1`, `spawn/3`, `!/2`, `send/2`, and `receive` (selective mailbox matching and `after 0`) over bounded process interleavings.

---

## Configuration & Bounds

Bounds can be configured via environment variables or keyword options to `Lynx.Rosette.check/2`, `Lynx.falsify/3`, or `Lynx.verify/3`:

| Option | Environment Variable | Default | Meaning |
| --- | --- | --- | --- |
| `:timeout` | `LYNX_ROSETTE_TIMEOUT` | `30` | Total seconds for the falsifier run |
| `:solver_timeout` | `LYNX_ROSETTE_SOLVER_TIMEOUT` | `2000` | Per-query Z3 solver timeout in milliseconds |
| `:max_combos` | `LYNX_ROSETTE_COMBOS` | `250` | Max input shape combinations per law |
| `:max_steps` | `LYNX_ROSETTE_STEPS` | `300000` | Max total function calls per law |
| `:max_path_calls` | `LYNX_ROSETTE_CALLS` | `400` | Max calls along a single symbolic path |

---

## What Rosette Can and Cannot Prove

Rosette is backed by an SMT solver (Z3), so it sits between random property testing and full theorem proving:

- **Where Rosette gives real (bounded) proofs**:
  - For non-recursive laws over **integers and booleans** (e.g. `is_integer(x) and is_integer(y)`), `unsat` from Z3 proves the property for **all** mathematical integers, not just sampled values.
  - For fixed-size shapes (small lists, tuples, maps, fixed-length byte binaries) and bounded concurrent schedules, `PASS (bounded)` proves that **no counterexample exists within those bounds**. For bounded domains (such as fixed-width protocol frames, finite state transitions, or arithmetic invariants), Rosette's bounded proofs can already provide strong, automated assurance without writing a Lean proof.
- **Where Lean is still required**:
  - **Unbounded data & induction**: Proving a law for *arbitrary-length* lists, binaries, or maps requires structural induction in Lean.
  - **General termination**: Rosette unrolls recursion up to `:max_path_calls`.
  - **Kernel-checked trust**: Rosette trusts `falsifier.rkt`, Racket, and Z3; Lean produces a proof term checked by Lean's small kernel (and optional independent checkers via `LYNX_EXPORT`).

---

## Architecture

- [`lib/lynx/rosette.ex`](../lib/lynx/rosette.ex) — Elixir driver, mode/env handling (`LYNX_ROSETTE`), BEAM pre-pass & confirmation, JSON serialization, and report formatting.
- [`lib/lynx/rosette/server.ex`](../lib/lynx/rosette/server.ex) — Persistent Racket worker GenServer (`--server` mode).
- [`lib/lynx/case.ex`](../lib/lynx/case.ex) & [`lib/lynx.ex`](../lib/lynx.ex) — Integration into `Lynx.Case`, `Lynx.verify/3`, and `Lynx.falsify/3`.
- [`rosette/falsifier.rkt`](../rosette/falsifier.rkt) — CPS symbolic evaluator for Lynx's JSON IR with explicit path-forking (avoiding Rosette state-merging blowup) and Z3 solving.
- [`rosette/concurrent.rkt`](../rosette/concurrent.rkt) — Immutable process table and bounded interleaving scheduler for concurrent laws.
- [`test/lynx/rosette_test.exs`](../test/lynx/rosette_test.exs) — ExUnit test suite (`mix test --only rosette`).
