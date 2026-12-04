# A Shen backend for Lynx

**This is a fork of Lynx with a Shen proof-checking backend.** It reuses the
existing Erlang/Elixir extraction, Core lowering, dependency analysis, law
predicates and JSON intermediate representation. It checks proofs in Shen
and can tree-shake the checker with Yggdrasil. The Shen path does not build
or invoke Lean.

The base revision is `c17d7f8dffcd1dba5baf62c1262352f0383d1796` of
[josevalim/lynx](https://github.com/josevalim/lynx). The existing
`src/lynx_core_to_leanj.erl`, `lib/lynx/translation.ex`, and
`lib/lynx/bytecode.ex` are unchanged. Their original tests remain in place.
The upstream license is retained in the repository root.

## Run it

From the repository root:

```sh
python3 Shen/scripts/bootstrap.py
make -C Shen verify test
make -C Shen test-native
```

Bootstrap requires Python 3.10+, `git`, a C compiler, `make`, `tar` and
`bash`. It installs pinned Shen/JIT, Yggdrasil and Elixir tools locally.
It reuses an OTP 27 installation with compiler sources/debug information;
on Debian 13 amd64 and arm64 it can extract the pinned OTP packages locally, including
`erlang-src`, without changing system packages. Other platforms require a
compatible OTP 27 installation first.

The commands do the following:

| Command | Result |
| --- | --- |
| `make -C Shen verify` | Check the original upstream `sum.json` using Shen certificates |
| `make -C Shen test` | Run upstream frontend regressions, live Erlang/Elixir/ExUnit integration, and backend regression tests |
| `make -C Shen native` | Build the tree-shaken reusable checker and check the original fixture through it |
| `make -C Shen test-native` | Also run live integration, hostile-certificate and JSON protocol tests through the native checker |

The source archive contains code and evidence. Native binaries and third-party
toolchains are reproduced by these commands. Existing upstream Lean sources
remain in the fork as references and to retain the default Lean backend.

## Use the original law DSL

The following is the same pattern exercised by `test/lynx/shen_test.exs`:

```elixir
defmodule SumShenTest do
  use ExUnit.Case
  use Lynx.Case, backend: :shen

  def sum([]), do: 0
  def sum([head | tail]), do: head + sum(tail)

  laws "sum" do
    law empty,
      expects: sum([]) == 0,
      proof: "(normalize)"

    law singleton(x),
      requires: is_integer(x),
      expects: sum([x]) == x,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
  end
end
```

Compile and run with `LYNX_BACKEND=shen`; select `backend: :shen` in the law
module as shown. The build environment variable skips Lean's build, while
the explicit backend option chooses the verifier. The ordinary default
remains `:lean`.

For direct control, use the existing public API:

```elixir
reports =
  Lynx.verify(module_or_debug_info_beam, laws,
    backend: :shen,
    cache: false,
    debug_dir: "tmp/shen-verification"
  )

true = Enum.all?(reports, &(&1.status == :ok))
```

The law maps retain their existing `name`, `requires`, `ensures` or `reaches`,
and `proof` fields. Supply inert certificate strings in `proof`. Source functions need
debug information, as in normal Lynx use. `Lynx.Case` retains it automatically.
There is no new source annotation or `-spec` requirement.

For direct Mix commands outside the Make targets, add the local tools to PATH:

```sh
export PATH="$PWD/Shen/.tools/elixir/bin:$PWD/Shen/.tools/otp/bin:$PATH"
export ERL_FLAGS="+S 2:2"
export LYNX_BACKEND=shen
mix test test/lynx/shen_test.exs
```

To use the compiled checker in the same API or DSL, also set:

```sh
export LYNX_SHEN_CHECKER="$PWD/Shen/build/checker/lynx-shen-checker"
```

## The first upstream fixture

The original `test/fixtures/translations/sum.json` is consumed directly. It
contains six translated function definitions, including the actual
`Erlang.lists.sum` dependency, and three theorem nodes:

| Original law | Original statement | Shen certificate |
| --- | --- | --- |
| `sum_empty/0` | Empty sum returns zero | `(normalize)` |
| `sum_singleton/1` | If the original integer predicate returns true, singleton sum returns its argument | Exhaustive integer/noninteger case split |
| `sum_empty_again/0` | The original empty-sum statement again | Reuse of the previously checked identical statement |

The separate certificate table is `Shen/proofs/sum.sexp`. It replaces the
proof payloads for this fixture, not the translated function or law bodies.
Live API and DSL calls put the same certificate text in `proof.source`
through the existing frontend.

```sh
Shen/bin/lynx-shen fixture test/fixtures/translations/sum.json \
  --proofs Shen/proofs/sum.sexp \
  --out Shen/build/fixture-host
```

The theorem still ranges over the original dynamic Erlang terms:

> For all original law arguments, if the translated `requires` computation
> returns exactly the atom `true`, the translated `ensures` computation
> returns exactly the atom `true`.

For the singleton proof, the integer branch checks the actual sum body.
The noninteger branch includes floats, atoms, lists, maps, functions and
every other noninteger Erlang term. It discharges the implication only
because the original `is_integer` predicate returns false there.
Removing the precondition makes the certificate fail. No typed input
domain is substituted for the original law.

## What has been ported

`Shen/shen/runtime.shen` implements a conservative symbolic consumer of the
existing leanJ representation, based on Lynx's runtime/result definitions and
the relevant Erlang primitive behavior.

| Existing Lynx responsibility | Shen implementation |
| --- | --- |
| Core extraction, reachable dependencies, purity metadata, program assembly | Original frontend, unchanged |
| Pure values and successful/exceptional results | Symbolic Erlang values and `ok` / `error` results |
| Direct local/remote calls | Resolve the actual translated module, function and arity |
| Binds, returns, ordered guarded matches and raises | Interpret their original leanJ nodes with source environments |
| Integer arithmetic and comparisons | Exact decimal arithmetic, truncating division/remainder, conservative symbolic addition |
| Tuples, maps and lists | Constructors, patterns, exact map keys, shadowed entries, indexing and list operations |
| Exceptions and control flow | `try`, re-raise, stacktrace, short-circuit booleans, membership and pure mutual groups |
| Law statement construction | Resolve the original helpers in the generated `.laws` namespace |
| Proof checking | Fixed certificate rules in `Shen/shen/kernel.shen` |
| Backend process protocol | `Lynx.Shen` plus `Shen/scripts/runner.py` |

The runtime does not replace `lists:sum` with a handwritten summary. A
regression changes the supplied imported definition and observes the changed
result. Live tests compare the entire request sent to Shen against direct
`Lynx.Translation.verify/assemble` output.

The admitted values are variables, exact integer literals, atoms, nil, cons,
tuples and maps. Patterns include these constructors, wildcards and aliases;
map-pattern keys must currently be closed values. Declarations include ordinary
pure `def`, pure `mutual` groups and `theorem` nodes. Dispatching mutual
groups require a validated `apply` dispatcher and pure call closure. Computations
use single-value returns/binds, direct calls, ordered matches, supported pure
exceptions and the control forms above. Symbolic parameters continue to denote
all Erlang terms even when a particular constructor is not admitted as a literal.

Integers and numeric source-variable IDs retain their exact decimal strings.
Concrete integer arithmetic is independent of the host's integer width: only
individual digits, carries and finite collection indices use host numbers.
Division truncates toward zero and a nonzero remainder has the dividend's sign.
Addition normalization also uses integer associativity and zero identity after
both operands are established to be integers. Different symbolic expressions are
never treated as evidence of inequality. General symbolic multiplication,
division and arithmetic decision procedures are not implemented.

There are **42 registered runtime entrypoints**, up from four in the first
milestone. They are all present in the pinned upstream `Lean/modules.json`:

| Family | Entrypoints |
| --- | --- |
| Integer arithmetic | `+/1`, `+/2`, `-/1`, `-/2`, `*/2`, `div/2`, `rem/2`, `abs/1` |
| Comparisons and booleans | `</2`, `=</2`, `>/2`, `>=/2`, `==/2`, `=:=/2`, `/=/2`, `=/=/2`, `and/2`, `or/2`, `not/1` |
| Predicates | `is_integer/1`, `is_number/1`, `is_atom/1`, `is_boolean/1`, `is_list/1`, `is_tuple/1`, `is_map/1` |
| Lists and tuples | `hd/1`, `tl/1`, `length/1`, `++/2`, `tuple_size/1`, `element/2`, `setelement/3` |
| Map guard BIFs | `map_size/1`, `map_get/2`, `is_map_key/2` |
| `maps` module | `get/2`, `find/2`, `is_key/2`, `put/3`, `remove/2`, `from_list/1` |

All rows except the last refer to `erlang`. This is an entrypoint inventory,
not full-domain coverage or a completion percentage. Arithmetic and ordering
currently support integer cases; float arithmetic and the complete Erlang term
order are absent. Undecided symbolic inputs block checking. In particular,
unsupported comparisons do not become catchable `badarith` exceptions.

Map equality compares visible bindings independently of insertion order and
uses exact equality for keys. `maps:to_list/1` and map iteration are absent:
choosing a convenient concrete enumeration would not reproduce the upstream
model's opaque enumeration. The `erlang:map_get/2` and `is_map_key/2` aliases are
needed because OTP can lower the corresponding `maps` calls to guard BIFs.

## Proof rules and limits

The initial four certificate rules are:

```lisp
(normalize)
(vacuous)
(cases-integer "x" INTEGER-PROOF NONINTEGER-PROOF)
(use "Original.Module.laws" "prior_theorem" ARITY)
```

`normalize` must produce a successful `true` result for the actual expectation.
`vacuous` needs a definitive false or exceptional result from the actual
requirement. An unknown result, unsupported operation, or exhausted evaluator
cannot establish vacuity. The case rule checks both parts of the exhaustive
integer/noninteger partition of an original theorem parameter. `use` requires
an already checked theorem with exactly the same helper identities and arity.

Unknown proof rules, missing or extra certificates, duplicated keys, native
trust declarations and executable-looking proof forms are rejected. Proof
strings are read as exactly one inert data form. They cannot register Shen
datatype rules, invoke Prolog, or call `eval`.

The symbolic evaluator has a normalization-depth budget of 1,000. Exhaustion
produces `blocked` and fails verification. This limits what the current
checker can establish; it never becomes an assumed return value or an
Erlang exception. Successful proofs remain universally quantified over the
law arguments, rather than bounded by a list length or an integer magnitude.

The checker supports structural list induction and scoped hypotheses. The
`sum_append` certificate proves the existing append law for arbitrary
integer lists. The higher-order fixture uses list induction and cases over
a checked set of callbacks. Concrete bitstring and floating-point operations
have partial coverage, and pure mutually recursive definitions can evaluate
finite calls. Unsupported terms and unresolved symbolic operations block
verification.

Concurrent execution has a separate single-process send-and-receive model.
The Lean audit proves that an exact terminal replay for this fragment
establishes `Lynx.reachable` for the corresponding translated result.
The Shen verifier accepts `(single-root-replay TRACE)` for a request with one
closed `reaches:` law and one supported source definition. The certificate
uses a tagged JSON array of indexed events, with literal Shen strings; the
checker requires the original helper to terminate with atom `true`. The
[replay documentation](tests/single_root_replay.md) describes the event
format. The Lean theorem covers the decoded model; correspondence with the
shipped Shen reader and interpreter has executable tests. The same closed
shape supports `(single-root-all-runs)` for `expects:` when the sent atom
matches the receive pattern and the result is atom `true`. Other concurrent
programs need separate proof rules. In particular, `(spawn-send-all-runs)`
accepts a closed `expects:` law whose root spawns one child that sends an atom
to its captured parent PID. The checker validates the emitted closure,
dispatcher entry, matching infinite receive, and final atom `true`.
The same spawn shape sending literal `hello` supports `reaches:` with
`(spawn-send-replay ((0 spawn) (0 send) (0 handle) (0 receive) (0 parent-exit) (0 child-exit)))`.
The indices and events select the exact schedule audited in Lean.

`(zero-timer-roundtrip)` checks a closed `expects:` or `reaches:` law
whose helper calls `send_after(0, self(), tick)`, discards the reference,
and receives `tick` indefinitely before returning `true`. The generated
helper is covered by the Lean audit. Cancellation and positive delays
are outside this certificate.

A closed law may name a pure zero-argument `requires:` helper in the same
module that returns a literal atom. The witness and all-runs certificates
require that atom to be `true`. Use `(closed-root-vacuous)` when it is another
atom.

The sequential checker accepts `(dictionary-roundtrip put_get)` and
`(dictionary-roundtrip erase_get)` for helpers that use the same argument as
the process-dictionary key. The recognized checks are strict equality of
`get(Key)` with the value just inserted or with `undefined` after erasure,
respectively. The proof applies to arbitrary Erlang keys and values.

The live OTP sequence tests also check that `lists:seq(1, n, 1)` has length
`n` and first element `1` for symbolic positive `n`. One induction binds both
observations to the same returned list. The original sequence law for
arbitrary start, step, and index still needs a Shen certificate.

## Validation

The original milestone's reports remain under `Shen/evidence/`. The current
parallel port's corpus, comparison reports and benchmark samples are under
`Shen/evaluation/`; see its README for reproduction commands. The current
checks cover:

- The original upstream sum JSON through host and native checkers.
- Live compilation of the original Erlang `sum.erl` and its OTP dependency.
- Ordinary Elixir source and the existing ExUnit `laws` / `law` interface.
- Exact equality of the backend request and the existing assembled frontend
  output, including unchanged `requires` and `ensures` helper references.
- Rejection after an expectation is changed or its necessary precondition is
  removed.
- Live Elixir laws for arithmetic, tuple indexing, map access and caught errors.
- Direct comparison with the original Lean runner on identical translated
  program and law bodies, changing only the proof payloads.
- Exact large arithmetic checked independently against Python integers.
- Symbolic unknowns, shadowed map entries, improper lists, exception tokens,
  guarded matches and rejection of unsupported or malformed constructs.
- Repetition through the tree-shaken native checker, with source and binary
  hashes checked before verification.

The delivered comparison reports agreement on **358 laws**: **206 accepted**
and **152 rejected** by Lean, the Shen/JIT 0.13 host, and the native Shen
checker. No false law was accepted in this corpus. Every negative case compiled
its source modules and failed at its theorem; parser/setup rejection was not
counted as semantic agreement. Four true arithmetic laws rejected by the
original four-primitive backend now pass.

The clean Debian arm64 build at `e2fd7dd` ran without Lean or Lake using the
default pins (OTP 27.3.4.1 and Elixir 1.18.4). The host verification suite
passed 360 Python tests; the native suite passed 104 Python tests, along with
the live frontend runs. Example skips identify laws or
OTP/Elixir functions that the selected backend or runtime does not yet support.

The tests include exact large integers, large source identifiers, lexical
capture, unknown earlier match clauses, divergence, improper lists, loose
numeric equality, invalid refinements and false theorems. UTF-8 strings are
transported as validated byte sequences. Tests preserve distinct Unicode
atom names and embedded NULs; a Unicode collision found during implementation
is covered by permanent regressions.

The current native metadata and Yggdrasil manifest are included in the
evaluation records. `cannot-reach=eval` describes the generated checker slice;
it is not a proof that the compiler or tree shaker preserves semantics.
Historical baseline measurements are explicitly separated from this version's
measurements. Absolute paths in records describe the evaluation machine.
The current native artifact is **2,174,912 bytes** (about 2.07 MiB), with
**168 retained Shen kernel definitions**. These are deployment-size figures,
not proof-completeness or soundness measurements.

## Measured performance on Shen/JIT 0.13

Twenty rounds per mode checked the same original `sum.json`: six function
definitions and three laws. Only the proof payloads differed between backends.
Medians in milliseconds were:

| Backend | Fresh verifier process | Retained protocol process |
| --- | ---: | ---: |
| Shen/JIT 0.13, source-loaded checker | 120.72 | 83.34 |
| Shen/JIT 0.13, Yggdrasil native checker | 63.37 | 17.46 |
| Lean 4.36.0, ordinary kernel checking | 1,664.49 | 1,250.92 |

Fresh-process performance was approximately 13.8 times faster for the Shen
host and 26.3 times faster for the native checker on this workload. The retained
protocol still starts a Shen checker for every request. All runs disabled
proof-result caching; OS file caches were warmed. The measurement includes the
JSON verifier boundary, and excludes toolchain builds and the shared source
frontend. Raw samples, source hashes and machine details accompany the report.

These three simple laws fit the small fixed certificate checker. This benchmark
does not measure inductive, higher-order, or concurrent proofs. Its assurance path
also differs from Lean's. A separate comparison of the original four-primitive
backend on Shen/JIT 0.11 and 0.13 found similar fresh-process medians; the runtime
version upgrade alone did not establish a material speed improvement.

## Remaining work

Shen can check the supported fragments without Lean, but does not yet cover
all original Lynx laws. Open milestones include the general OTP sequence,
queue split, sort, array update, symbolic codecs,
Gregorian and ISO conversion, and additional quantified SVBench laws.
The original Gregorian leap-year and day cycles, multiplication commutativity,
all three Ackermann, Fibonacci, and Hanoi laws, and both GCD and
McCarthy 91 laws verify on both Shen checkers. Both original zip/unzip
roundtrips verify from fresh translations; the
[`zip_unzip/1` check](scripts/verify_original_zip_unzip.exs) explicitly includes
its `proper_list/1` proof dependency. The signed division
example uses `Integer.ceil_div/2`, absent in Elixir 1.18.4. The original
signed division contract verifies on pinned Elixir 1.20.4 with both Shen
checkers; the checker rejects a false remainder-sign mutation.

The concurrency
certificates cover specific closed programs. General process races, positive
timer semantics, and an end-to-end proof linking the shipped checker to the
runtime model remain open. The generated two-worker example has a Lean
all-schedules proof and a separate Shen schedule audit; the Shen checker
does not yet admit that law. The synchronous self-exit audits recognize a
fresh translation of the original single law and prove the modeled all-runs
result. The generated Shen probe selects a candidate; complete
JSON-to-runtime correspondence and production admission remain open.
The pinned OTP 27 release does not export `rand:shuffle_s/2`. On OTP 29,
the original `shuffle_short_consumes_nothing/3` law verifies with its
original successful-return requirement and the validated dispatcher.
The general `shuffle_permutes` law still needs a certificate.

## Trust boundary

The trusted implementation includes the original Lynx translation, the data
transport, the ported runtime/normalizer, the fixed Shen certificate kernel,
and the Shen compiler/runtime. Native verification additionally relies on
Yggdrasil and the native builder. The runner checks exact theorem coverage,
source hashes and native binary metadata before recording success.

**The new checker's soundness has not itself been mechanically proved.**
Lynx's Lean proofs do not automatically transfer to this implementation.
The tests and host/native agreement provide implementation evidence. A
complete port needs to reconstruct the runtime theorems and proof support
for each added feature, including fixed points and concurrent reductions.

The original `Lean/modules.json` is retained as static frontend metadata for
which BIFs Lynx knows about. It does not declare those BIFs implemented in
Shen: the Shen validator has its own strict supported-primitive checks.

## Toolchain and configuration

`Shen/toolchains.json` pins Lynx, Yggdrasil, Shen/JIT 0.13 with Shen kernel
43.7, Elixir 1.18.4 for OTP 27, and the local Debian OTP packages. The fresh
bootstrap checks downloaded archive hashes and the Yggdrasil git revision.

Useful overrides:

| Variable | Meaning |
| --- | --- |
| `LYNX_BACKEND=shen` | Skip the Lean build during Mix compilation |
| `LYNX_DEBUG=shen` | Print verification reports for law groups using Shen |
| `LYNX_SHEN_HOST` | Shen/JIT executable used by the verifier |
| `LYNX_SHEN_CHECKER` | Native checker plus adjacent `checker.json` metadata |
| `LYNX_SHEN_PYTHON` | Python executable used by the Elixir protocol client |
| `LYNX_SHEN_YGGDRASIL` | Pinned Yggdrasil source checkout for native builds |
| `LYNX_SHEN_ELIXIR` | Existing Elixir executable used for toolchain checks and Mix targets |
| `ERLANG_SHEN_ESCRIPT` | Existing OTP escript whose bin directory is used for toolchain checks and Mix targets |

To use the tested OTP 29.1.2 and Elixir 1.20.4 pair, supply both override
paths to the installed toolchain:

```sh
ERLANG_SHEN_ESCRIPT=/path/to/otp/bin/escript \
LYNX_SHEN_ELIXIR=/path/to/elixir/bin/elixir \
make -C Shen check-tools verify test-native
```

Bootstrap also accepts the earlier `ERLANG_SHEN_HOST` and
`ERLANG_SHEN_YGGDRASIL` tool-location overrides. Native builds need the Shen/JIT
source tree surrounding its `build/shen-jit` executable. The bootstrap
installs that layout. No external service or AI API key is needed.

The next porting work is broader checked runtime coverage and proof rules
for induction/fixed points, using upstream fixtures as compatibility targets.
Shen Prolog or Maude can later search for candidate proofs while the fixed
Shen checker remains responsible for accepting them.
