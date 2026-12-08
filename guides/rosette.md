# Rosette Bounded Falsifier

Lynx includes an optional [Rosette](https://emina.github.io/rosette/)-backed bounded falsifier (`rosette/falsifier.rkt`) that runs directly on the same JSON IR Lynx sends to Lean.

Its goal is a **fast developer inner loop**: when you are drafting pure, higher-order (`apply`), or sequential laws in Elixir or Erlang, you can search for counterexamples in seconds **before** spending time writing Lean proofs.

```text
Write Elixir/Erlang laws
        │
        ▼
LYNX_ROSETTE=only mix test --only laws
        │
        ├── FAIL (counterexample) ──► Fix law or code (seconds)
        │
        └── No counterexample ──────► Write ~LEAN proof & verify in Lean
```

> [!IMPORTANT]
> Rosette is a **falsifier**, not a replacement for Lean's kernel. Even when Z3 finds no counterexample over all integers/booleans, that result trusts `falsifier.rkt`, Racket, and Z3 rather than a kernel-checked proof term. Always verify final laws with Lean.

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

Because `LYNX_ROSETTE=only` skips Lean completely, it prints a loud warning to `stderr` (`WARNING: LYNX_ROSETTE=only skipped Lean verification — no proofs were checked!`) so a green test run cannot be mistaken for verified proofs.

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

### 1. Catching a sparse edge case (`x = 123456`)

Random fuzzing rarely hits an exact integer needle, whereas Z3 solves for it directly:

```elixir
law no_magic_number(x),
  requires: is_integer(x),
  ensures: x != 123_456
```

```text
Rosette found a counterexample:
  Elixir.Example._laws.no_magic_number: x = 123456 -- ensures returned false (confirmed on BEAM; repro: `Example.no_magic_number(123456)`)
```

*(As a real-world version-mismatch example, running `LYNX_ROSETTE=only` on `examples/elixir/range.exs` under Elixir 1.19.2 catches `left = 0, right = -1` for `Integer.extended_gcd/2`, which changed in Elixir 1.20 where that law is proven in Lean.)*

### 2. Exhaustive integer/boolean search (`PASS (all ints/bools)`)

When `requires:` strictly constrains every parameter to integers/booleans (confirmed against a non-matching sentinel) and every path terminates without hitting a bound or unmodelled construct, Z3 searches all mathematical integers/booleans:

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
Rosette found no counterexample over all integers/booleans: Elixir.BitwiseLawsTest._laws.mask_is_byte: no counterexample over all integers/booleans (1 paths)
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

---

## Output & Statuses

Each law reports one of six statuses:

- `PASS (all ints/bools)` — Every parameter was confirmed to be constrained to integers/booleans (or 0 parameters), every path terminated without hitting bounds or unmodelled constructs, and Z3 found no counterexample over all integers/booleans.
- `PASS (bounded)` — Every modelled path within the configured shape/recursion bounds satisfied the law.
- `FAIL (counterexample)` — A concrete counterexample was found. For `Lynx.Case` laws, the concrete arguments are emitted as JSON and confirmed directly on the BEAM (with a 100ms timeout per call and a copy-pasteable repro call).
- `VACUOUS` — `requires:` was never satisfied, warning that the law holds vacuously.
- `PARTIAL` — No counterexample was found, but some paths hit an unmodelled construct or a search bound.
- `SKIP` — The law was left to Lean (e.g., concurrent laws or `reaches:` laws).

Anything Rosette does not model ends that path as `not modelled` (`PARTIAL`/`SKIP`) and **never** produces a false `FAIL`. Any internal `[ERROR]` in the falsifier raises immediately rather than passing silently.

---

## What Is Modelled (and What Is Left to Lean)

- **Purities**: `pure`, `apply` (higher-order functions & closures), and `sequential` `ensures:` laws.
- **Left to Lean**: Concurrent laws (`spawn`, `send`, `receive`, `reaches:`, `server_law`, links, monitors, timers) are intentionally left to Lynx's own OTP concurrency model and `lynx_counterexample` / `lynx_native` search so semantics never drift.
- **Hybrid BEAM + SMT (for `Lynx.Case`)**: Runs a timed (100ms/call) concrete boundary pre-pass on the BEAM before invoking Rosette, and confirms Rosette counterexamples on the BEAM from structured JSON arguments (never `Code.eval_string`).
- **Persistent Racket worker**: `Lynx.Rosette.Server` keeps a single warm `racket rosette/falsifier.rkt --server` process across `laws` blocks (disable with `LYNX_ROSETTE_SERVER=0`).
- **`requires:`-guided shapes**: Statically infers parameter types (`is_integer`, `is_boolean`, `is_binary`, `is_list`, `is_tuple`, `is_map`, `is_atom`) and struct shapes from `requires:`, confirming each narrowing against a non-matching sentinel before excluding other shapes.
- **Data types & ops**:
  - Symbolic integers and booleans (backed by Z3 via Rosette), including bitwise operators (`band`, `bor`, `bxor`, `bnot`, `bsl`, `bsr`)
  - Atoms, lists, tuples, maps, and struct-aware shapes
  - Byte-aligned symbolic binaries (`<<b1, b2, ...>>` with `0 <= b <= 255`), byte-aligned `bitstring_pattern` matching and `bitstring_constructor`, `is_binary/1`, `is_bitstring/1`, `byte_size/1`, `bit_size/1`, `binary_to_list/1`, `list_to_binary/1`, `iolist_to_binary/1`, `binary_part/3`
  - Sequential process state (`self/0`, `make_ref/0`, `is_pid/1`, `is_reference/1`, process dictionary `get/0,1`, `put/2`, `erase/0,1`)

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

## Architecture

- [`lib/lynx/rosette.ex`](../lib/lynx/rosette.ex) — Elixir driver, mode/env handling (`LYNX_ROSETTE`), timed BEAM pre-pass & JSON-based confirmation, and report formatting.
- [`lib/lynx/rosette/server.ex`](../lib/lynx/rosette/server.ex) — Persistent Racket worker GenServer (`--server` mode).
- [`lib/lynx/case.ex`](../lib/lynx/case.ex) & [`lib/lynx.ex`](../lib/lynx.ex) — Integration into `Lynx.Case`, `Lynx.verify/3`, and `Lynx.falsify/3`.
- [`rosette/falsifier.rkt`](../rosette/falsifier.rkt) — CPS symbolic evaluator for Lynx's JSON IR with explicit path-forking (avoiding Rosette state-merging blowup) and Z3 solving.
- [`test/lynx/rosette_test.exs`](../test/lynx/rosette_test.exs) — ExUnit test suite (`mix test --only rosette`).
