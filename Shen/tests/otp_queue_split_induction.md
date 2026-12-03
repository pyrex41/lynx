# OTP queue split worker induction

`test_otp_queue_split_worker.py` checks the translated OTP front worker for
all nonnegative `index` and `spare`: whenever `length(front) = index + spare`,
the worker returns, with arbitrary rear and accumulators. Its induction
specializes the checked hypothesis at `index - 1` and the actual tail,
and the list-length inversion rule establishes the recursive precondition.
The empty and non-list cases are closed from the checked length fact.
The proof rejects a worker mutation that drops the moved element.

This is **not** yet the queue split partition law: existence of a result does
not say that the result contains all the input elements in the right order.
The remaining invariant must relate both output queues to the input using
the actual `queue:to_list`, append, and reverse workers, while tracking the
length of the unconsumed suffix. The rear worker needs the symmetric invariant;
the `split/2` caller must then select the appropriate worker using its
front-length and rear-length arithmetic. No such decomposition theorem is
claimed by the totality test.

The ordered successor step is now checked separately: given recursive facts
for prefix length, `++`, `lists:reverse/2`, and the translated worker, it
derives the corresponding facts for a cons prefix and the exact output tuple.
The step rejects dropped and swapped output shapes. It still needs to be
connected to an induction whose existential witnesses include the moved
prefix, remaining suffix, and reversed accumulator; checking the step alone
does not establish that such witnesses exist for every input.
