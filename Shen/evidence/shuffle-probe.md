# OTP 29 shuffle capture

`Shen/scripts/verify_shuffle_probe.exs` runs the live backend on the
translated original short-list law and its OTP dependencies. Its placeholder
certificate is useful for capturing the original dispatch and apply expressions.

```
bash ../lynx-shen-team mix run Shen/scripts/verify_shuffle_probe.exs \
  Shen/proofs/shuffle_short_probe.shen /tmp/shuffle-live-debug
```

The live path validates the OTP 29 translation and rejects the placeholder
certificate at the original short-list theorem. Running the original example
directly does not exercise Shen: its unchanged laws explicitly select Lean,
and the container reported that `lake` was unavailable.

`apply-returns` and `with-scoped-aux` have positive and false-target mutation
tests on a separate dispatcher program. These tests do not establish either
shuffle law. The eventual-depth return and dispatcher-dependent obligations
for the original program remain open.

The live request can also be checked directly against the actual translated
OTP 29 `rand:shuffle_r/4`:

```
bash ../lynx-shen-team python3 Shen/scripts/inspect_shuffle_returns.py /tmp/shuffle-live-debug
```

The return judgment proves the nil and singleton branches for all symbolic
bitstream and state values. A changed-state conclusion is rejected, as is
substitution of the distinct `dummy_seed` dispatcher identity for
`dummy_next`; retaining the original identity is accepted. This uses the
host checker on the original translation, not the complete original law or
its native checker. The main law remains blocked by symbolic `seed_s` before
the relevant branch is reached. `shuffle_short_probe.shen` records an
incomplete case split and is expected to fail.

The same live request also checks the original seed path for the restricted
case `alg = dummy`, `seed = [x]`, with independent integer refinements
`0 <= x < 2^58`. The actual OTP `dummy_seed/1` returns `x`, and
`seed_s(dummy, [x])` returns an explicitly checked state whose handler contains
the original, distinct `dummy_next` and `dummy_uniform` closures. The checker
also establishes the existential seeded-state return, both short
`shuffle_s/2` returns, and the original expectation helper for `[]` and `[h]`;
the false expectation is rejected. These are host-checked instances of the
original translation, not a proof for other algorithms or seed values.

The low-bit-mask simplification used here is guarded by integer-ness and both
range cuts; tests also reject missing bounds, non-integers, non-contiguous
masks and off-by-one upper bounds. Map witnesses are limited to distinct
literal atom keys, avoiding ambiguous duplicate-key representations.

The original short law in this worktree has no `valid_seed?` predicate: its
premise is `shuffle_returns(list, alg, seed) and at_most_one(list)`. Its Lean
proof extracts the seeded-state witness from that successful-return premise.
Replacing it with an input restriction would prove a weaker law.

As a diagnostic only, `inspect_seed_matrix.py` checks the `mk_alg/1` clauses
in the pinned OTP BEAM against its listed algorithms (plus `default`), and
checks seed-state existence and the unchanged expectation helper for `[]` and
`[h]`, each with one concrete integer, tuple and list seed. It also rejects
claiming the expectation returns `false` for these inputs. All 30 concrete
seed-state checks and 60 positive/60 opposite-result checks passed on the host:

```
bash ../lynx-shen-team python3 Shen/scripts/inspect_seed_matrix.py /tmp/shuffle-live-debug
```

This is not an exhaustive proof for those seed shapes, nor a source-code
mutation test or a native-checker result. For example `[1, 2]` is rejected by
OTP for `exs64` and `dummy` (`too_many_seed_integers`); the successful list
sample is `[1]`. A universal result still needs a checked inversion of the
original successful-return premise (or a complete branch proof), including its
eventual-depth and dispatcher conditions.

An isolated `required-call` return-judgment prototype now follows only
unconditional strict AST prefixes (`andalso` left operand, bind computation,
and statically named calls). Its search fuel limits syntactic traversal only;
it does not bound the witnessed call's eventual return. Against the live
OTP request, the original successful requirement proves existence of a
`rand:seed_s(alg, seed)` return. Reversing its arguments is rejected, as is an
AST mutation that replaces `shuffle_returns` with `true` and removes the seed
call. Unit tests reject traversal into a short-circuited right operand, a bind
continuation, and a try node.

This prototype has not been reviewed or integrated into the production
dispatcher gate. Extraction alone does not yet prove even the nil branch:
the seed result remains abstract, and evaluation of the dependent shuffle
requires additional checked structural information or a second inversion.
No full-law positive or native result is claimed.
