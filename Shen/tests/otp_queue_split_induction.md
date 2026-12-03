# OTP queue split worker induction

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

`test_queue_original_caller.py` checks the zero-index branch of the actual
translated `split_preserves_ordered_partition:ensures` with the original
`requires` fact and checked facts for both lengths and `queue:to_list`.
Separately, it checks totality of append and reverse from the original
`proper_list` guard. The length and `to_list` facts have **not yet been
discharged within the zero-index certificate**, so this is not a complete
proof of the branch under only the original guard.
