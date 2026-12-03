# OTP array update: certificate obligation

The target is the unchanged `set_obeys_update_contract` law in
`examples/otp/array.exs`, over **all terms** for which the first `array:set/3`
returns. Testing arrays created by `array:new` is useful regression coverage,
but is not a proof of that law: its precondition does not require a canonical
array or bound the tree depth.

A useful intermediate judgment mirrors the existing Lean proof. For every
successful `set(Index, First, Array)`, derive a nonnegative integer index `i`,
an original integer size `n`, a cached tuple `cache`, a valid position `p`,
and fields `z`, `fixed`, `default`, `ci`, `tree`, `bits` such that:

* `size(Array)` returns `n`, `ci <= i + z < ci + 16`, and `p` is the
  corresponding one-based tuple position.
* For **every** replacement value `v`, `set(Index, v, Array)` returns the
  same prepared array except that position `p` contains `v`, and its size is
  `max(n, i + 1)`.

The key is that preparation of the tree and cached leaf does not depend on
the replacement value. Once established, readback and a second write take the
cache-hit path, giving readback, size, and exact last-write-wins. The proof
must cover cache hits, cache misses, in-capacity growth, tree growth, fixed
arrays (whose out-of-range update fails), arbitrary defaults, and successful
operations on noncanonical inputs. The recursive growth and bit-finding
operations require a sound rule for successful results of partial recursive
computations; finite evaluation alone cannot establish this judgment.

The missing obligation is a checked derivation of this prepared-array judgment
from the **translated installed OTP definitions**, plus a checked connection
from it to the original requires/ensures theorem. An AST recognition shortcut,
a finite collection of closed examples, or assuming this judgment as a
certificate primitive would not establish the original law. The existing
`shen_array_parity_test.exs` explicitly checks that normalization alone rejects
the symbolic contract.

`test/lynx/shen_array_otp_regression_test.exs` exercises fixed, sparse, default,
growth, overwrite, and boundary cases against the real installed OTP module;
its false readback mutation is rejected. These tests are evidence about those
instances only. `shen_array_parity_test.exs` additionally checks a closed true
and false OTP program through the Shen backend.

## Checked cache-hit milestone

`test/lynx/shen_array_symbolic_test.exs` checks three symbolic theorems through
the translated installed OTP module: the exact prepared tuple, readback, and
last-write-wins. The first value, final value, default, replaced old value, and
tree are independent arbitrary terms. The index (1), size (2), offset (0),
fixed flag (`true`), cached index (0), cache shape, and bits (0) are fixed.
The unchanged remaining cache slots equal the default. A wrong result and a
short malformed cache are rejected. These certificates use the existing
normalizer, not an assumed array axiom. They establish one cache-hit instance
of the invariant, not the general successful-set judgment.

`Shen/evaluation/array_original_probe.py` selects Shen in a scratch copy of the
original example, removes Lean-only termination options, and replaces its Lean
proof with normalization. It preserves the original law and assumptions and
expects the verifier to reject it until a general certificate is available.

## Sparse miss and growth

`test/lynx/shen_array_miss_symbolic_test.exs` checks prepared tuple, readback,
and overwrite for a sparse miss and for growth across two radix levels. These
are quantified over an arbitrary old cache term: the checker follows the actual
translated OTP workers and proves that this term is embedded, uninspected, in
the resulting tree. Thus successful `set` alone cannot exclude a malformed old
cache. A bad tree and altered output metadata are rejected. The same positive
and negative certificates have been checked with the native checker.

These are structural statements about the old cache, but the indices, initial
tree, and depths are still fixed. A proof by induction over arbitrary worker
depth and the admissible trees is still missing. In particular, do not infer
that a successful miss implies the old cache is a 16-tuple; at a cache hit,
success requires only enough tuple elements for the selected `setelement`.

## Unbounded first-child carry

`test/lynx/shen_array_path_symbolic_test.exs` checks an actual induction over
arbitrary (including improper) list terms. At every cons, its Erlang model calls
the translated OTP `array:set` sparse-miss path, confirms that the first child
of the returned tree is the old cache, and recurses using the **new tree** as
the next cache. The induction hypothesis universally quantifies the cache and
value, so it applies to this changed recursive argument. A mutation inspecting
the second child instead is rejected using the same induction structure.

This is an unbounded theorem about repeated OTP sparse misses and supplies a
first-child wrapping witness, not a theorem about an arbitrary single
`grow_1` invocation. The list head is deliberately ignored; it represents
depth, not arbitrary radix digits. Establishing conformance of this repeated
operation with `grow_1` at arbitrary bit depths, then tracking arbitrary
`set_leaf_1` branches and successful malformed inputs, is still required
before deriving the prepared-array judgment.

## Direct OTP worker bridge and integer interface

`test/lynx/shen_array_worker_symbolic_test.exs` creates a scratch module from
the installed `array` BEAM abstract forms, changing only its module attribute
and adding exports for `grow_1/3`, `set_leaf_1/3`, and `get_leaf/4`. It checks that each
worker's abstract function is identical after recompilation. The scratch law
therefore calls translated OTP worker bodies, not a handwritten copy. The
following are deliberately **expected rejections**, not proven laws:

* With the exact assumption `I < (1 bsl (S + 4))`, normalization does not
  prove `grow_1(I, Tree, S) =:= {Tree, S}`. Its false `S + 4` mutation is
  also rejected, so rejection is not evidence for either proposition.
* Normalization of an inline conditional does not prove the `set_leaf_1`
  base branch. Separating the same assumption into `requires` and splitting
  integer bounds **does** prove `is_integer(S), S =< 0 ->
  set_leaf_1(I,S,C) =:= C` for arbitrary `I` and `C`. The corresponding false
  tuple-wrapping mutation is rejected using the same proof structure.

For the integer-value lane, the needed checked interface is:

1. Symbolic integer addition/subtraction, exact Erlang signed `bsl`, `bsr`
   and `band`, and comparisons, with failures and guard semantics preserved.
2. A usable returned-true guard fact for `I < (1 bsl (S + 4))`, sufficient
   to select the identical worker branch; and the dual fact for recursion.
3. An induction measure over nonnegative multiples of four, with the
   induction hypothesis generalized over the tree accumulator, capable of
   relating `S + 4` and `S - 4` without assuming termination.
4. For `set_leaf_1`, a witness for `(I bsr S) band 15` in `0..15` and the
   corresponding one-based `setelement` position, including arbitrary
   successful, potentially noncanonical, input terms.

Once these are available, use the direct-worker bridge to prove the recursive
growth relation and its tracked-path lookup, with an independent wrong-child
mutation. Then connect that checked relation to `set/3` and the original law;
the scratch module by itself does not supply this connection.

The direct-worker probe also states the generic positive-depth
`set_leaf_1` step using the exact expression `(I bsr S) band 15`, the recursive
call at `S - 4`, and the corresponding one-based `setelement`. It separately
states `0 <= digit < 16` for integer `I` and positive integer `S`, and includes a
wrong-child mutation. The radix range now checks symbolically, with its false
`digit < 15` mutation rejected. `LynxTest/ShenRadixDigit.lean` proves the
underlying signed mask bound against the runtime `band/2`. Plain normalization
still rejects the generic worker step and wrong-child mutation; the later
joint proof supplies the recursive returns as checked induction facts.

The draft arithmetic change adds `integer-bsr` and `integer-band15` symbolic
values in `Shen/shen/numeric.shen` and their integer classifications in
`Shen/shen/runtime.shen`. These overlap the numeric lane's shared files; merge
them manually with the division work. The `bsr` node is an exact opaque
expression introduced only for a provably nonnegative integer count: negative
counts are left shifts and may hit OTP resource limits. Concrete negative
shifts use the existing bounded implementation. Only a known integer masked
by exactly 15 acquires the range; unknown operands remain blocked.

The tuple interface now retains an exact symbolic radix-indexed `setelement`
on tuples with at least 16 fields. Reading the selected index returns the new
value, and a provably different concrete index reads the original field.
Symbolic worker tests check readback and preservation of field 17 for arbitrary
integer indices and positive integer shift arguments, with a false readback
mutation; low-level tests check
that an unknown selected field and a 15-field input remain blocked. The
kernel-checked `tupleWriteRead` theorem in `LynxTest/ShenRadixDigit.lean`
checks the underlying one-based runtime operation.

The direct-worker probe now checks the following closed auxiliary implication:
for every integer `I` and `S`, and arbitrary `C` and `R`, if the actual
translated `set_leaf_1(I,S-4,C)` returns `R`, then the actual translated
`set_leaf_1(I,S,C)` has a successful return. The proof introduces the
antecedent locally, checks it as a scoped fact, splits on `S < 1`, and unfolds
the worker; replacing the scoped premise with the return at `S - 8` is
rejected. This is partial correctness, not an axiom asserting that the
recursive call terminates.

For every nonnegative integer `S`, arbitrary integer `I`, and arbitrary term
`C`, the probe now checks a strong-induction certificate that the **actual
translated** `set_leaf_1(I,S,C)` returns. It handles `S < 4` by direct
evaluation and uses the induction hypothesis at `S - 4` otherwise, binding
the returned child as a scoped fact. Negative integer depths are covered by
the separately checked base-branch law. A mutation that requests the
induction hypothesis at `S - 3` is rejected. This proves totality for integer
indices and depths, not the output shape or original `set` law. The probe also
measures and checks the actual OTP worker's selected path and untouched
siblings at depths 0 through 256 bits; those finite checks do not prove the
general output shape.

For the next composition theorem, OTP `get_leaf` tests `E = []` before testing
`S = 0`, returning a default tuple in that case. Consequently
`get_leaf(I,S,set_leaf_1(I,S,C),D) = C` needs at least `C ≠ []` and a depth
that reaches zero by repeated subtraction of four. Arbitrary nonnegative
depths suffice for `set_leaf_1` termination but not for this readback: e.g.
depth 1 descends to -3, where `get_leaf` does not have its `S = 0` base case.
The eventual `set/3` proof must derive the required aligned depth and cache
facts from successful OTP execution, rather than assume canonical arrays.

The bridge checks zero-depth constructor/getter composition for every
nonempty leaf term and arbitrary index/default, splitting list and non-list
cases. It separately checks that an empty leaf produces a 16-element default
tuple; false alternatives are rejected. It now also checks a positive-depth
step with explicit successful constructor and getter premises at `S - 4`,
and rejects a getter mutation that changes the index. The proof checks the
actual `get_leaf` call on an exact symbolic tuple update; it neither assumes
the recursive returns nor treats the output shape as an axiom.

The blocker was in `sr.constructor-mismatch`: it treated all `[ev-var ...]`
terms as shape-unknown, even when `sr.shape` knew the term was a tuple. This
prevented `get_leaf` from rejecting its leading `[]` pattern. The draft fixes
that only when the known shape differs from the tested constructor; tests
retain unknown behavior for untyped terms and for tuple patterns against an
opaque tuple. Merge the `Shen/shen/runtime.shen` change with other shared
runtime work. Its link to the original `set` theorem remains open.

The scoped return interface has a checked stride identity for the actual
constructor worker: a return at `(k - 1) + (k - 1) + (k - 1) + (k - 1)`
also holds at `(k + k + k + k) - 4`, for integer `k`. The `-3` mutation is
rejected. The draft canonicalizes checked additive expressions by collecting
literal offsets without rearranging other summands. The induction explicitly
derives the equivalent predecessor facts with `normalize-return` before
scoping them; runtime fact lookup remains exact.

The arithmetic/return bridge is now used in a checked aligned joint induction.
For every nonnegative integer `k`, integer index `i`, nonempty term `c`, and
default `d`, the actual translated OTP workers have one shared witness `h`:
`set_leaf_1(i,4*k,c)` returns `h`, and `get_leaf(i,4*k,h,d)` returns `c`.
The proof handles the nonempty base by splitting list and non-list terms, and
uses the linked witness at `k - 1` as two scoped recursive return facts. It
does not assume that `c` is a tuple. A wrong predecessor is rejected.

The draft `deterministic-return` certificate rule addresses the witness
alignment needed by that induction. It substitutes a bound witness only in a
requested proposition after separately checking both successful return facts
for the **same arguments and same validated pure call**, and checking the
proposition for the original witness. It rejects a witness appearing in the
call arguments, capture, unscoped substitutions, and non-pure call closures;
it never rewrites assumptions or cached/scoped facts. The OTP worker probe
checks this rule using two symbolic `set_leaf_1` witnesses and an actual
`get_leaf` proposition, and rejects wrong-call, wrong-value, and circular
witness mutations. This is a residual proof rule, not the completed joint
induction; the aligned joint proof uses a checked paired-evaluation rule
instead. That rule evaluates the pure constructor and then the pure getter
using the *same actual result* as its witness, checking both returns. It does
not invent a term or assert either call terminates.

The remaining obligation is to derive aligned depth and a suitable nonempty
leaf from every successful original `set`, including fixed, growth, sparse,
and malformed inputs, then connect the worker result to the unchanged update
contract. The checked worker theorem alone does not establish that contract.
