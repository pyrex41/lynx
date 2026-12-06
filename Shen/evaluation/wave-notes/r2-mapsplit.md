# R2 map-split lane

## Result

No law closed. The exact-map prototype was removed as required; this lane
retains only this note. No example, law `requires:`, or law `expects:` was
changed. The claimed seven map-struct inputs do not match these laws' actual
parameter shapes: the Bloom filter and array parameters are tuples, while the
Decimal law parameters are integers. The map split therefore either creates
the wrong shape or leaves the earlier-pattern obligation undecided.

## Refinement encoding considered

For `cases-map "variable" ("field1" ...) map-proof other-proof`, the prototype
used:

- Positive branch:
  `[variable [map-fields [field1 ...]]]`, plus one fresh bound parameter per
  field. Evaluating the variable materialized an `ev-map` containing exactly
  `[[ev-atom field1] [ev-var field1]]`, etc. No other keys are present; field
  values are arbitrary.
- Complement branch:
  `[variable [not-map-fields [field1 ...]]]`. This means the value is not a map
  with exactly that atom-key set.

The branches are exhaustive because every Erlang term either is a map whose
key set is exactly the listed set, or is not. The variable must be an
unrefined law parameter; field names must be distinct and fresh relative to
law parameters and existing refinements.

This is an exact-key-set split, **not** a partial-key split. Elixir `%{a: x}`
also matches `%{a: x, b: y}`; that superset belongs to the complement branch
above, but still matches the source pattern. Treating the complement as
“pattern does not match” would be unsound. The form cannot express partial key
sets, nested patterns, or guards. In the Decimal attempts below, the
complement correctly left the partial struct-pattern obligation undecided.

Adding this checker form would change what certificates can ask the checker to
accept, so it is a trust change. A temporary prototype was committed and its
trust-card inventory check passed (`138` dispatch pairs); both the prototype
and its trust-card row were then removed because it closed no law. The shipped
trust card and checker are unchanged.

## Law probes

All commands used the original laws and the committed prototype. None was
accepted. The final `lynx-explain` result for each command was:

| Law | `lynx-explain` result |
| --- | --- |
| `BloomFilterProofsTest.no_false_negatives/2` | `normalize-failed ... evaluated=[error error [ev-atom function_clause]]` |
| `BloomFilterProofsTest.insert_keeps_members/3` | `normalize-failed ... evaluated=[error error [ev-atom function_clause]]` |
| `BloomFilterProofsTest.union_from_lists/4` | `normalize-failed ... evaluated=[blocked earlier pattern is undecidable]` |
| `BloomFilterProofsTest.accepted_queries/1` | `normalize-failed ... evaluated=[error error [ev-atom function_clause]]` |
| `DecimalProofsTest.integer_round_trip/1` | `normalize-failed ... refinements=[[integer [not-map-fields [__struct__ coef exp sign]]]] evaluated=[blocked earlier pattern is undecidable]` |
| `DecimalProofsTest.integer_compare/2` | `normalize-failed ... refinements=[[left [not-map-fields [__struct__ coef exp sign]]]] evaluated=[blocked earlier pattern is undecidable]` |
| `ArrayProofsTest.set_obeys_update_contract/4` | `normalize-failed ... evaluated=[error error [ev-atom badarg]]` |

Representative exact commands and outputs:

```text
$ python3 Shen/evaluation/probe_law.py --example examples/deps/decimal.exs --module DecimalProofsTest --name integer_round_trip --certificate-text '(cases-map "integer" ("__struct__" "coef" "exp" "sign") (vacuous) (normalize))'
rejected
lynx-explain: rejected law=[Elixir.DecimalProofsTest.laws integer_round_trip 1] certificate=[cases-map integer [__struct__ coef exp sign] [vacuous] [normalize]] statement=[law [Elixir.DecimalProofsTest.laws integer_round_trip 1] [integer] [Elixir.DecimalProofsTest integer_round_trip:requires] [Elixir.DecimalProofsTest integer_round_trip:ensures]]
normalize-failed expectation=[Elixir.DecimalProofsTest integer_round_trip:ensures] params=[integer] refinements=[[integer [not-map-fields [__struct__ coef exp sign]]]] evaluated=[blocked earlier pattern is undecidable]

$ python3 Shen/evaluation/probe_law.py --example examples/otp/array.exs --module ArrayProofsTest --name set_obeys_update_contract --certificate-text '(cases-map "array" ("size" "max" "default" "elements" "fix") (normalize) (normalize))'
rejected
lynx-explain: rejected law=[Elixir.ArrayProofsTest.laws set_obeys_update_contract 4] certificate=[cases-map array [size max default elements fix] [normalize] [normalize]] statement=[law [Elixir.ArrayProofsTest.laws set_obeys_update_contract 4] [index first last array] [Elixir.ArrayProofsTest set_obeys_update_contract:requires] [Elixir.ArrayProofsTest set_obeys_update_contract:ensures]]
normalize-failed expectation=[Elixir.ArrayProofsTest set_obeys_update_contract:ensures] params=[index first last array] refinements=[[array [map-fields [size max default elements fix]]] [size bound] [max bound] [default bound] [elements bound] [fix bound]] evaluated=[error error [ev-atom badarg]]
```

The other five commands were:

```text
python3 Shen/evaluation/probe_law.py --example examples/bloom_filter.exs --module BloomFilterProofsTest --name no_false_negatives --certificate-text '(cases-map "filter" ("m" "k" "bits") (normalize) (normalize))'
python3 Shen/evaluation/probe_law.py --example examples/bloom_filter.exs --module BloomFilterProofsTest --name insert_keeps_members --certificate-text '(cases-map "filter" ("m" "k" "bits") (normalize) (normalize))'
python3 Shen/evaluation/probe_law.py --example examples/bloom_filter.exs --module BloomFilterProofsTest --name union_from_lists --certificate-text '(cases-map "m" ("field") (normalize) (normalize))'
python3 Shen/evaluation/probe_law.py --example examples/bloom_filter.exs --module BloomFilterProofsTest --name accepted_queries --certificate-text '(cases-map "filter" ("m" "k" "bits") (normalize) (normalize))'
python3 Shen/evaluation/probe_law.py --example examples/deps/decimal.exs --module DecimalProofsTest --name integer_compare --certificate-text '(cases-map "left" ("__struct__" "coef" "exp" "sign") (vacuous) (normalize))'
```

Each ended in `rejected` and the `lynx-explain` result shown in the table.
There is no accepted law, so a same-law false mutation was not applicable; no
mutation result is claimed.

## Test environment

- `python3 Shen/evaluation/check_trust_card.py` passed on the temporary
  prototype (`certificate forms checked: 138`; the source and card change are
  not retained).
- `make -C Shen test` could not start: `Shen/.tools/shen-jit/build/shen-jit`
  is missing.
- `python3 -m unittest discover -s Shen/tests` ran 493 tests, with 451 skipped,
  3 failures, and 8 errors. The failures/errors requiring the host all reported
  `Missing Shen/JIT. Run python3 Shen/scripts/bootstrap.py`.
- `make -C Shen verify` stopped with the same missing Shen/JIT error.
- `python3 Shen/scripts/bootstrap.py` could not install the toolchain because
  this host lacks the pinned Erlang/OTP 27 toolchain; it requested setting
  `ERLANG_SHEN_ESCRIPT`.
