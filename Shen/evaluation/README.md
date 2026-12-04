# Reproducing the backend evaluation

These scripts compare the Shen backend with the repository's Lean runner over
the same translated leanJ corpus. They are external evaluation tools, not part
of the checker or its trust boundary. The corpus checks finite behavior; it is
not a soundness proof.

## Tool setup

From the repository root, install the pinned Lean toolchain and build its
runner:

```sh
elan toolchain install "$(cat lean-toolchain)"
export LEAN_TOOLCHAIN="$(dirname "$(dirname "$(elan which lean)")")"
export PATH="$LEAN_TOOLCHAIN/bin:$PATH"
(cd Lean && lake build Lynx.Runner)
```

Install the pinned Shen/JIT and native checker if needed:

```sh
python3 Shen/scripts/bootstrap.py
python3 Shen/scripts/runner.py build-checker
```

Set explicit executable paths for the corpus and benchmark commands. With
the default bootstrap and checker build locations:

```sh
export LYNX_SHEN_HOST="$PWD/Shen/.tools/shen-jit/build/shen-jit"
export LYNX_SHEN_CHECKER="$PWD/Shen/build/checker/lynx-shen-checker"
```

`LYNX_EVAL_REPO` can point the Lean protocol and benchmark scripts at a
repository checkout when the scripts are copied elsewhere. By default they
derive the repository root from their own location. `LEAN_TOOLCHAIN` names the
installed Lean toolchain root (the directory containing `bin/lean`); the
protocol adds its `bin` directory to `PATH`. The runner defaults to
`Lean/.lake/build/bin/Lynx-Runner`, with `LYNX_LEAN_RUNNER` available as an
override.

## Run the complete comparison

The delivered `corpus/combined-cases.json` contains all **358** cases: 172
baseline cases, 170 expanded cases, 13 map alias/guard cases and three cases
using the original upstream mutual-recursion fixture. It records 206 expected
true laws and 152 expected false laws. The combined corpus updates the four
old arithmetic gaps to expect acceptance by the expanded checker.

Use this file for the current backend comparison:

```sh
python3 Shen/evaluation/corpus/run_shen.py \
  --repo "$PWD" --cases Shen/evaluation/corpus/combined-cases.json \
  --host "$LYNX_SHEN_HOST" --out Shen/evaluation/corpus/shen-host-results.json
python3 Shen/evaluation/corpus/run_shen.py \
  --repo "$PWD" --cases Shen/evaluation/corpus/combined-cases.json \
  --host "$LYNX_SHEN_HOST" --checker "$LYNX_SHEN_CHECKER" \
  --out Shen/evaluation/corpus/shen-native-results.json
python3 Shen/evaluation/lean/check_corpus.py \
  --corpus Shen/evaluation/corpus/combined-cases.json \
  --out Shen/evaluation/lean/combined-results.json
python3 Shen/evaluation/compare.py
```

The comparison checks corpus hashes, complete case coverage, matching checker
sources, verdicts, and whether negative cases fail at the theorem rather than
at program setup. All three backends agree in the delivered records. These
finite checks do not prove equivalence for all Erlang programs or inputs.

## Original-law release ledger

Run `elixir Shen/evaluation/original_laws.exs > inventory.json` from the
repository root. This reads the fixed Lean reference commit from Git without
running its examples. It inventories 109 positive law declarations and
four intentional error examples.

On each pinned OTP/Elixir toolchain, run the unmodified reference examples
through the shared frontend with `LYNX_CAPTURE_TRANSLATED_LAWS` set to an
empty evidence directory. The export happens before proof checking; a capture
is not a successful Lean or Shen verdict. Run the ported examples with
`LYNX_BACKEND=shen LYNX_DEBUG=shen LYNX_CACHE=0` in separate fresh host and
native checkouts and retain each run's evidence directories as written.
For native runs set `LYNX_SHEN_CHECKER` to the rebuilt executable.

```sh
python3 Shen/evaluation/check_original_laws.py --otp 29 \
  --inventory inventory.json --reference reference-29 \
  --host host-29 --native native-29 > ledger-29.json
```

The command exits nonzero while any ledger row is unresolved. Missing API
evidence and the expected translation failure are not yet automatically
classified as closed. A worker test or a law with the same name and a
different translated body does not close the corresponding row.

When a Shen port lives in a split example module, replay its certificate on
the original capture with `replay_original_laws.py`. Pass `--certificates`
a JSON object keyed by the original `Elixir.Module.laws.name/arity`, with
certificate source strings as values. The script changes only the theorem
selection and proof payload, runs both checkers into a new `--out` directory,
and produces evidence the ledger can consume.

## Component corpus generators

The generators require an explicit repository path because they import the
fixture constructors from `Shen/tests`:

```sh
python3 Shen/evaluation/corpus/generate.py \
  --repo "$PWD" --out Shen/evaluation/corpus/cases.json
python3 Shen/evaluation/corpus/generate_expanded.py \
  --repo "$PWD" --out Shen/evaluation/corpus/expanded-cases.json
```

The original `cases.json` preserves the first milestone's four known arithmetic
gaps for historical comparison. Use `combined-cases.json` above for the current
expected Shen verdicts. `alias-cases.json` and `mutual-cases.json` contain the
supplemental cases as complete, inspectable inputs. The Lean and Shen corpus
runners write incremental JSON reports so an interrupted run can be inspected.

At `f989343`, Lean 4.36.0 and both Shen/JIT 0.13 builds agreed on all 358
cases in `corpus/combined-cases.json`. Each accepted the same 206 cases.
The corpus measures agreement on its fixed inputs; the live original
laws and the concurrent schedule audits run separately.

## Compare current backends

The 20-round benchmark compares Shen/JIT 0.13 host execution, the same Shen
checker compiled to its native/Yggdrasil target, and Lean:

```sh
python3 Shen/evaluation/shen/benchmark_backends.py --current-only \
  --shen-host "$LYNX_SHEN_HOST" \
  --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --rounds 20 \
  --output Shen/evaluation/shen/benchmark-results.json
```

The benchmark uses the original three sum laws. Source functions and theorem
predicates are identical; only proof payloads differ because the Shen checker
and Lean accept different proof languages. The script checks this condition
before timing.

The timed boundary is the JSON verification protocol. Fresh-process samples
include verifier startup; retained-process samples reuse the protocol process.
An untimed warm-up populates OS file caches, while proof-result caches are
required to be unused. The Shen adapter launches its native checker for each
request even in retained-process mode. Toolchain builds and the shared
Erlang/Elixir frontend are outside the measured boundary. This small workload
does not characterize general proof search or induction, and its Shen checker
and Lean kernel have different assurance paths.

### `sum_append` and the live sum example

With the toolchain built and both pinned verifiers available, run:

```sh
python3 Shen/evaluation/shen/benchmark_backends.py --current-only --include-lean \
  --shen-host "$LYNX_SHEN_HOST" --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --lean-request Shen/evaluation/shen/sum-append/lean-request.json \
  --shen-request Shen/evaluation/shen/sum-append/shen-request.json \
  --rounds 10 --output /tmp/lynx-sum-append-verifier.json
python3 Shen/evaluation/shen/benchmark_frontend.py --example sum --rounds 8 \
  --shen-host "$LYNX_SHEN_HOST" --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --output /tmp/lynx-sum-frontend.json
```

At `ef7b42f` on Linux arm64 with OTP 29.1.2, Elixir 1.20.4, Shen/JIT
0.13, and Lean 4.36.0, the medians were:

| Backend | Fresh verifier | Retained verifier | Live sum example |
| --- | ---: | ---: | ---: |
| Shen/JIT host | 240 ms | 192 ms | 697 ms |
| Yggdrasil native | 70 ms | 43 ms | 519 ms |
| Lean | 1,352 ms | 1,100 ms | 2,051 ms |

The first two columns time both laws in the paired `sum-append` requests.
The live column uses the sum law through Mix with compiled dependencies
and proof caching disabled.

To include the quantified `sum_append` certificate in the protocol
benchmark, pass the captured requests for the original sum example:

```sh
python3 Shen/evaluation/shen/benchmark_backends.py --current-only \
  --shen-host "$LYNX_SHEN_HOST" \
  --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --lean-request Shen/evaluation/shen/sum-append/lean-request.json \
  --shen-request Shen/evaluation/shen/sum-append/shen-request.json \
  --rounds 8 --output /tmp/lynx-sum-append-verifier.json
```

The historical `benchmark-results-baseline.json` is optional and is not
required by these scripts. If a baseline file is present beside the benchmark
script, its SHA-256 is recorded; the script refuses to overwrite it. Benchmark
results are separate output artifacts and should be retained alongside the
command, tool versions, and machine details for review.

## Measure the original sum example end to end

```sh
python3 Shen/evaluation/shen/benchmark_frontend.py \
  --shen-host "$LYNX_SHEN_HOST" \
  --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --rounds 8 \
  --output /tmp/lynx-sum-frontend.json
```

This benchmark runs the original `sum_empty` and quantified `sum_append`
laws through the public Lynx DSL. It measures a fresh Mix process, example
compilation, frontend translation, and verification with the result cache
disabled. It warms up each backend and excludes the initial Mix build.
The ARM64 report for revision `2da9254` includes every timing sample.

Pass `--example reverse` to measure `reverse_empty` and the accumulator-
generalized `reverse_list` induction on the same three backends. All three
execute `examples/reverse.exs` and select their proof through the example's
backend setting.

## Original even/odd certificate and mutation

The canonical inputs are the live `examples/svbench/recursive/even_odd.exs`,
its `Shen/proofs/svbench_even_odd.sexp` certificate, and
`test/lynx/shen_even_odd_mutation_test.exs`. The test compiles a mutation from
the example's actual definitions and law (changing only `even?(1)` from `0` to
`1`), then asks Lynx to reject the *original* certificate. Do not maintain a
second handwritten law or a separately copied mutation fixture.

From the repository root, with the pinned tools on `PATH`, run the unchanged
law and the mutation test:

```sh
export LYNX_BACKEND=shen LYNX_CACHE=0 MIX_ENV=test
mix run examples/svbench/recursive/even_odd.exs
mix test test/lynx/shen_even_odd_mutation_test.exs
```

To substitute a sequent-prototype certificate while keeping the same source
law and mutation, set `LYNX_SHEN_EVEN_ODD_CERTIFICATE` to its `.sexp` file for
the mutation test. This is the adapter boundary: only the proof input changes.

For native runs, build the checker from the same checkout:

```sh
make -C Shen native
export LYNX_SHEN_CHECKER="$PWD/Shen/build/checker/lynx-shen-checker"
mix run examples/svbench/recursive/even_odd.exs
mix test test/lynx/shen_even_odd_mutation_test.exs
```

The host and rebuilt native runs both passed on this checkout. Host wall times
were **1.005 s** for the live positive example (`LYNX_CACHE=0`) and **3.630 s**
for the mutation test; native wall times were **0.783 s** and **0.813 s**,
respectively. The mutation test includes a native OTP counterexample
(`odd?(2) == 1`, while `rem(2, 2) == 0`) before asserting certificate rejection.
These are end-to-end smoke timings including fresh Elixir/Mix process startup,
not verifier-only benchmark measurements.

## Replay one-law verifier benchmark

`shen/root-replay/` contains a paired, one-law `reaches:` request exercising
the single-root self/send/receive/exit replay path. The verifier input is
captured from a true-returning helper: its program sends `hello` to itself,
receives it, and returns `true`; this is distinct from the ordinary
`Shen/tests/fixtures/self_roundtrip.erl` fixture, whose return value is `hello`.
The request records that fixture's repository-relative source origin for
traceability; do not infer the captured helper's return value from the fixture
alone. The paired Shen and Lean requests differ only in proof payload.

Run from the repository root, after building the native checker and Lean
runner as above:

```sh
python3 Shen/evaluation/shen/benchmark_backends.py --current-only \
  --shen-host "$LYNX_SHEN_HOST" --shen-native-checker "$LYNX_SHEN_CHECKER" \
  --lean-request Shen/evaluation/shen/root-replay/lean-request.json \
  --shen-request Shen/evaluation/shen/root-replay/shen-request.json \
  --rounds 3 --output Shen/evaluation/shen/root-replay/benchmark-results.json
```

The recorded Linux arm64 run reports protocol medians (fresh / retained
verifier, milliseconds): Shen/JIT 0.13 host **174.6 / 150.9**, Yggdrasil
native **43.7 / 17.1**, and Lean 4.36.0 **1,236.9 / 964.0**. These are
one-law verifier-only measurements, not frontend timings. For comparison, the
separate live sum frontend benchmark above includes Mix startup, compilation,
translation, and verification; its reported numbers must not be conflated with
these protocol medians.
