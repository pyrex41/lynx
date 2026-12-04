# OTP queue split worker induction

## Original-law ledger result

The complete certificate at `a4a4d070` proves
`Elixir.QueueProofsTest.laws.split_preserves_ordered_partition/2`
with the original `requires:` and `expects:` from reference commit
`c17d7f8dffcd1dba5baf62c1262352f0383d1796`. It composes the integer
and queue shape cases, zero, both interiors, the front/rear boundary,
and the endpoint. Fresh shared-frontend captures and the exact replay
tool produced these results:

| OTP / Elixir | Original host | Original native | Swapped append host | Swapped append native | Queue ledger row |
| --- | --- | --- | --- | --- | --- |
| 27.3.4.1 / 1.18.4 | verified | verified | rejected | rejected | verified |
| 29.1.2 / 1.20.4 | verified | verified | rejected | rejected | verified |

The rejection on all four runs was `certificate does not prove the
original Lynx theorem: Elixir.QueueProofsTest.laws.split_preserves_ordered_partition/2`.
The control changed only the order of the two `++` operands in
`split_contract`. Both OTP versions returned `[:a, :b, :c, :d, :e]`
in the original order and `[:c, :d, :e, :a, :b]` in the swapped order
at index `2` for `{[:e], [:a, :b, :c, :d]}`.

Host and native agreed on the following transport SHA-256 hashes:

| Input | OTP 27 | OTP 29 |
| --- | --- | --- |
| Original | `a3e1391445bd7d0554c1ab5b28582c980f48cdef384cbebbb2952efa7d598eec` | `7cdf80a2beb7e03bcda1eb2cb5c215c5b7516c2ca69ce95fdf373e4091108ea4` |
| Swapped append | `1370866457be2942670b5a1c039b279b0dc6de476d40bfedab777d86d83d647e` | `d15df3fafd8aa94d1599b48871ad695b4fe70d0dda6075e5078e74adc0621739` |

All runs used certificate-table SHA-256
`8689aeb4b9db77be14fd813b48b8e834a96be711d74ce1a70d95336c09b15a10`.
The native checker binary SHA-256 was
`ec4835a97303506332d762b2b8219b9120976cb6186ae3fd95b5c7ac6d0eb09c`.
The certificate can be exported for `replay_original_laws.py` by setting
`LYNX_QUEUE_CERTIFICATE_PATH` to an output file when running
`test_queue_ordered_to_list`.

## Branch development

The front-interior caller certificate now takes the worker's decomposition
as its premise and checks the actual `queue:split/2` call and original
`split_preserves_ordered_partition` expectation. It recovers the moved
prefix from the left queue's reversed rear and associates the two appends
used by `queue:to_list/1`. Reversing the two results in the original
expectation is rejected. A second certificate discharges the worker result,
prefix, suffix, and suffix append by composing the checked worker induction
with append and reverse existence. The front-interior certificate
projects the exact public guard to obtain both lengths. For a front
`[head | tail]` and positive index `n + 1`, it splits on
`index < length(front)`. The strict branch derives the worker's spare
as `length(front) - index` and recovers the required length equation
by normalization. It rejects swapping the two outputs in the original
expectation. The resulting judgment is conditional on the strict
front-interior comparison; the other public branches still need
composition. This does not close the ledger row.

The end-index branch with a positive rear length now also checks for
arbitrary front and rear lists. The checker derives the original list
using reversal and append, verifies the actual `queue:split/2` return,
and rejects an off-by-one index. A swapped append is not a false control
for this branch because the right result is empty.

At a symbolic public index, the checker projects `index <= queue.len`
from the original guard by checking the strict bind that computes the
length. Given measured front and rear lengths and the endpoint's lower
bound, the two comparisons force equality with the total. The proof
then uses this equality to check the original expectation at the public
index. The endpoint certificate obtains both measured lengths from the
original guard and branches on whether the rear length is positive.

For the rear-interior branch, the checked caller uses the exact
`split_r1_to_f2/5` argument order: its fourth argument keeps the first
rear cell as the new right rear. The certificate checks the public split
and ordered claim from the worker and list witnesses, and rejects
swapping the two results. Lean audits the reversal/append identities
and the rear-interior index decomposition. The composed caller derives
the worker and every reversal and append witness by induction,
reverse-with-accumulator composition, and append association. It derives
both lengths from the original guard and computes the worker index from
the unchanged public index under the strict rear-interior comparisons.
The same certificate rejects the swapped append in that interval.
The combined certificate for `index > length(front)` uses a single
pair of measured lengths: it checks the rear-interior worker below
the total, and derives equality with the total from the unchanged
guard at the endpoint. Dropping the guard makes this combined proof
fail, as does swapping the two result lists.

The front/rear boundary checks all inline partitions with a one- or
two-cell front and a zero-, one-, or two-cell rear, using arbitrary
symbolic elements. The swapped result is rejected for each nonempty
rear. The branches that call `lists:split/2` on longer lists still need
the unbounded partition proof in `test_queue_split_decomposition.py`.
That certificate checks the translated `lists:split/3` recursion with a
proper accumulator, then specializes to the empty accumulator and checks
the public `lists:split/2` wrapper. Its two results have the requested
lengths and append in order to the original input. Both a reordered
partition and a dropped accumulator element are rejected. When both
queue halves have at least three cells, the boundary certificate derives
their lengths from the original guard, instantiates the public partition
at each half-size, and checks the original expectation at the measured
front length. The five mixed short/long shapes also check from the
original guard, deriving the opaque tail length and evaluating the
short inline partition. The swapped append is rejected when the rear
is nonempty. The empty rear is a positive case because swapping an
empty result does not change the list. Composition with the other
public branches is still open.

`test_otp_queue_split_worker.py` checks the translated OTP front worker for
all nonnegative `index` and `spare`: whenever `length(front) = index + spare`,
the worker returns, with arbitrary rear and accumulators. Its induction
specializes the checked hypothesis at `index - 1` and the actual tail,
and the list-length inversion rule establishes the recursive precondition.
The empty and non-list cases are closed from the checked length fact.
The proof rejects a worker mutation that drops the moved element.

Totality alone is **not** the queue split partition law: existence of a result
does not say that the result contains all the input elements in the right order.

`test_queue_split_decomposition.py` now connects that step to structural
induction over the source list, generalizing the nonnegative index, spare
length, other queue half, and accumulators. If `length(source) = index + spare`,
it constructs
`prefix`, `suffix`, and `rev` satisfying all of:

* `length(prefix) = index` and `length(suffix) = spare`;
* `prefix ++ suffix = source`;
* `lists:reverse(prefix, acc) = rev`; and
* the actual front worker returns `{{rev, front2}, {rear1, suffix}}`, or the
  actual rear worker returns `{{suffix, front1}, {rear2, rev}}`.

The checker rejects a reversed decomposition goal and worker mutations
that drop or swap the moved element. These remain worker theorems, not yet a
proof of the public `queue:split/2` partition law: the caller's length
arithmetic and its composition with the original law are still needed.

`test_queue_original_guard.py` uses the translated original law in
`fixtures/otp_queue_original_law.json`, captured from the unchanged
`examples/otp/queue.exs` declarations under the pinned Shen backend (with
only the scratch module's backend/skip and proof certificate changed).
It proves that the original `proper_list` guard supplies a length witness and
that `valid_queue({rear, front})` supplies one for each half. A mutation that
accepts non-lists is rejected. This does not yet establish the caller law.

`test_queue_original_caller.py` proves the zero-index branch of the actual
translated `split_preserves_ordered_partition:ensures` under only the original
`requires` fact, for arbitrary queue halves. The certificate derives both
length witnesses from `valid_queue`, proves append and reverse total from
`proper_list`, and evaluates the actual `queue:to_list` with those checked
return facts. It rejects a mutation swapping the two split results.
This covers only the zero-index branch, not the full law.

The same test also checks the full-length boundary with a nonempty rear,
using the actual `split/2` and original `ensures`. That check still assumes
the two half lengths, the `to_list` result, and its proper-list length; it is
not yet a branch certificate under the original guard alone. It rejects a
mutation that swaps the boundary's left and right queue outputs.

`test_queue_ordered_to_list.py` checks an ordered decomposition using the
actual translated `queue:to_list/1`: for proper prefix, suffix and rear, and
checked reverse/append facts for the rear and right queue, it constructs a
front equal to prefix ++ suffix and a whole-list result equal to
prefix ++ `to_list({rear, suffix})`. It derives the necessary front-list
length from checked append and input lengths and rejects the opposite
concatenation order. The worker's reversed accumulator still has to be related
to the prefix for the original split law.

The test additionally checks the decomposition for an **existing** front,
not merely an existentially chosen one: a scoped deterministic append
equality identifies the association witness with the front returned by the
worker. Its length, reverse and append premises are still explicit; this is
not yet the original interior-branch `ensures` certificate.
