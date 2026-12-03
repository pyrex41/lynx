# OTP zip roundtrip: induction requirements

`Lean/LynxTest/ShenOtpZip.lean` checks the original
`examples/otp/lists.exs` `unzip_zip/2` law against the translated OTP 27
(`stdlib` 6.2.2.1) workers captured in
`Lean/LynxTest/Fixtures/ShenOtpZip.lean`. The law quantifies over arbitrary
Erlang terms, requiring both lists to be proper and have equal lengths. It is
not a bounded test. The audit excludes `sorryAx` and nonstandard axioms.
The example itself reports testing OTP 29.1.2; this fixture does not claim that
its generated source is the OTP 29 translation.

The checker now accepts `induct-paired-list` for two distinct theorem
parameters. It checks all constructor cases and supplies the conditional
induction hypothesis only in the cons/cons case, at the two exact tails.
`Shen/tests/test_paired_induction.py` checks the premise and tail scopes.

For the unzip worker, use the return judgment's `induct-list` on the outer
`forall` over pairs, nesting quantifiers for *both* accumulators inside the
induction body. The step can then instantiate the hypothesis with both
consed accumulators. The certificate still needs checked tuple
destructuring, reverse and append identities, and worker return and length
facts; the combined original law has no Shen certificate yet.

The symbolic `lists:reverse/2` primitive now consumes an already checked,
exactly matching recursive return fact after unfolding a cons. Its accumulator
must match the consed head, and the initial call is not replaced by a fact.
`test_return_judgment.py` checks these restrictions; this is an inference
building block, not a proof of either original roundtrip law.

`test_otp_unzip_worker.py` checks symbolic base and cons equations against
`fixtures/otp29_unzip_workers.json`, captured from OTP 29.1.2 / stdlib 8.1.1.
The accumulator variables and return values remain arbitrary; swapped
components are rejected. These are conditional equations using hypotheses for
recursive calls and reverse, not an induction certificate or the complete
accumulator invariant.

`Shen/scripts/capture_otp_zip_original.exs` selects only the original zip
group, explicitly sets the Shen backend, and replaces only Lean proof bodies
with a deliberately invalid capture placeholder. On the pinned host and native
checker this captures both original theorem definitions, but verification
rejects the first one as expected. It is not a positive law verification or
a meaningful false-law mutation test. Set `ZIP_LAW=unzip_zip` or
`ZIP_LAW=zip_unzip` to capture and check either original theorem on its own.
Both separately reject the placeholder on the pinned host and native checker.

The independent return judgment now has an exhaustive
`[cases-pair Variable Left Right PairProof OtherProof]` rule. For an in-scope
term with `bound` refinement, the pair branch replaces its free occurrences by a tuple of
two fresh, distinct bound terms in the goal, assumptions, checked facts and
allowed-call policy. The non-pair branch retains the original goal and adds
`not-tuple-arity 2`. Both branches are mandatory. Freshness is checked against
all existing scoped material, including binders, so the substitution cannot
capture a witness or let it escape. The rule follows term exhaustiveness and
substitution of equals; it does not assert a return or introduce an axiom.
Substitution respects the motive binder of both positive and negative integer
induction-hypothesis records; nested-scope regressions exercise both. Splitting
a `nonlist`-refined term is rejected rather than dropping its complement fact.
Direct tests cover a real tuple-pattern match, omitted and unproved non-pair
branches, aliasing, and attempted witness escape.

The rule is also used against the OTP 29 translated worker and the original
`pair_list` predicate to check a generalized existential cons step: if the
whole cons satisfies `pair_list` and every pair of heads gives a recursive
worker result with those heads added to the arbitrary accumulators, then the
whole worker call returns some result. The result witness is introduced by
the recursive premise and remains scoped to the pair branch; the non-pair
branch contradicts `pair_list`. A proof with the final accumulator order
swapped is rejected; this is rejection of that certificate, not a claim that
the weakened existential proposition itself is false. This conditional step
has not yet been combined with a completed accumulator induction or an
append/reverse relation.

`test_guarded_worker_totality_by_list_induction` now checks a complete,
generalized list induction over the translated OTP worker: assuming reverse/1
returns on proper lists, a `pair_list` input and arbitrary proper-list
accumulators produce a two-field tuple. The inductive cons case uses the
checked tail guard and fresh pair fields; the nil case uses the stated reverse
premise. A separately checked `with-aux` application specializes the result to
empty accumulators. Replacing the required two-field output by a one-field
tuple is rejected. This result remains conditional on reverse totality and
does not relate the output fields to append/reverse; it is not a certificate
for either original roundtrip law.

The reverse premise is now discharged in the independent return judgment:
`reverse/2` is total on a proper first list with an arbitrary accumulator by
list induction, and the actual OTP `reverse/1` wrapper is total on proper
lists by checking its short and longer clauses against that result. Composing
these certificates yields an unconditional guarded tuple-totality theorem for
`unzip/3`. This is still not the field-by-field accumulator equation.
The existing `list-predicate-tail` rule was generalized from a variable tail
to any exact symbolic tail; it retains the same checked predicate control
flow and requires the whole cons to have a checked true return. Direct tests
also reject an incorrect tail and a false whole-cons premise.

`test_first_projection_independent_of_second_accumulator` proves a further
unconditional relational theorem by induction over the original `pair_list`
guard: for arbitrary proper-list accumulators, changing only the second
accumulator leaves the worker's first output field unchanged. Both worker
calls are checked against the actual OTP translation and produce scoped tuple
witnesses; the proof discharges reverse totality. A mutation requiring the
first field of one result to equal the second field of the other is false:
a singleton pair of distinct atoms with empty accumulators is a concrete
counterexample. This independence result does not characterize the first
field as append/reverse of a projection and by itself proves neither law.

The independence theorem has a checked application that introduces a scoped
first-projection witness from the empty-accumulator worker result and uses
that same witness for an arbitrary proper second accumulator. Concrete checks
show distinct old/new second accumulators change the second output but not the
first. A separate universally quantified reverse/2 cons-step lemma accepts
an arbitrary tail term, including an improper one, and its swapped-head
mutation has a concrete counterexample. This step lemma is not the full
reverse/append composition identity.

`test_reverse_append_composition_with_arbitrary_rest_and_accumulator` now
checks that identity in relational form by induction: for a proper prefix and
arbitrary Erlang terms `rest` and `acc`, it constructs witnesses for
`prefix ++ rest` and `reverse(prefix, acc)` and proves that any successful
`reverse(rest, intermediate)` is exactly the result of
`reverse(prefix ++ rest, acc)`. No properness or termination is assumed for
`rest` or `acc`. Replacing the final accumulator by `rest` is rejected and
has a concrete counterexample. This identity has not yet been connected to
the worker result with a nonempty first accumulator.

`test_scoped_projection_feeds_reverse_append_composition` composes the
projection and reverse/append certificates: the first-field witness from the
original empty-accumulator worker call is also the first field when only the
second accumulator changes, and is the `rest` in a checked reverse/append
relation for arbitrary proper prefixes and arbitrary accumulators. A
swapped-field mutation is rejected (the singleton counterexample above
applies). This does not yet prove that a nonempty first accumulator's worker
output equals the composed value; by itself it proves neither original law.

`test_exact_projection_given_reverse_wrapper_compatibility` checks the
two-field accumulator induction and discharges its reverse-wrapper premise.
For every original `pair_list` input it constructs first and second projection
witnesses and proves that, for proper-list accumulators, successful
`reverse(a, first)` and `reverse(b, second)` returns determine the exact OTP
worker tuple. This is a checked general worker theorem, not a certificate for
the original laws.

`test_reverse_one_and_two_share_a_result_on_proper_lists` separately checks
that the OTP `reverse/1` wrapper and `reverse/2` with an empty accumulator
have a common return on every proper list. The scoped
`exists-reverse-equal` rule uses that witness and another independently
checked successful return from the identical pure `lists:reverse/2` intrinsic,
with exactly the same arguments, to rewrite a witness-scoped proposition.
Only a fresh existential name is rewritten; the surrounding context, facts,
refinements and allowed calls are unchanged. The rule relies on determinism
of this intrinsic and is deliberately not generalized to other dispatchers.
It requires independent proofs of existence, the known return and the
witnessed return, and checks capture avoidance. This trusted rule requires
independent review before integration.

`test_joint_zip_worker_and_unzip_accumulator_invariant` checks a joint
induction on the original `pair_list` input against the OTP 29 translated
`zip/3` and `unzip/3` workers. It constructs projection witnesses whose
`zip/3` result is the input and whose generalized proper-accumulator unzip
result has the exact two reverse-derived fields. A scoped application derives
the corresponding `zip/2` and empty-accumulator `unzip/3` results. Swapping
the projections in the zip worker claim is rejected; singleton pairs with
different elements are counterexamples. The witnesses are still existential,
so this does not yet prove the original `unzip_zip/2` law for its fixed input
lists.

The original OTP 29 `zip_unzip/1` law is now checked by both the pinned host
and native production kernels against the scoped original translation in
`fixtures/otp29_original_zip_laws.json`, using
`Shen/proofs/otp29_zip_unzip.sexp`. Only the target theorem is selected; its
original requirement, expectation, and translated program are unchanged.
The fixture runner parses the checked-in proof source and verifies it through
the selected production checker; the direct kernel test independently uses
the corresponding certificate tree.
The test changes the original contract's `=:=` to `=/=` and checks rejection
on both kernels; the mutated expectation evaluates false on `[]`.

The proof uses `local-forward-back` to derive `pair_list` from the original
requirement. This rule checks that source and target are pure definitions in
the same module and that the source body is exactly a local call of the
target with all original parameters in order. It needs independent review.
Wrong arguments, an impure target and a changed wrapper are rejected.

`Shen/scripts/verify_original_zip_unzip.exs` also verifies the unchanged
original law against a fresh translation on host and native. It compiles the
original two-law group (so Elixir retains the private helper), selects only
`zip_unzip/1` for verification, and explicitly includes `proper_list/1` through
the existing translation API as a proof dependency. It does not modify the
law, its guard, the shared frontend, or the peer law. With `ZIP_MUTATE=1` the
script changes equality to inequality in scratch source; both host and native
reject that false mutation. The fixed-input `unzip_zip/2` law is addressed by
the paired certificate below.

For the remaining law, `andalso-path` projects a direct variable-argument
call through an explicitly checked path in nested `andalso` syntax. Every
operand on that path must have returned true if the original guard returned
true; the rule requires a proof of that exact guard return. Against the
original translated `unzip_zip:requires/2`, a checked paired-cons step now
recovers both proper-list tail facts and proves the exact `zip/3` cons result
from a checked recursive worker return. Wrong paths, an unproved source,
changed guard calls, and a swapped pair are rejected.

`with-equal-guard-lengths` checks the exact original guard's two sequential
length binds and strict equality, including their dispatchers, arguments,
fresh non-shadowing binder names and source purity. Given a checked true
return, it introduces a scoped common nonnegative integer length and the two
length facts; a syntactic cons also gives a positive lower bound. It rejects
builtin-shadowed source definitions, wrong calls or arguments, changed
operators, shadowing, catch wrappers and malformed binds. The rule is trusted
checker code and requires independent review.

Using this rule with lead HEAD `6e221990`'s existing `length-cons-tail`,
`andalso-path`, `with-list-length` and integer normalization, the complete
paired induction checks: both tails have the same length `n - 1`, satisfy the
unchanged original guard, and the zipped result has the exact generalized
unzip accumulator contract. `Shen/proofs/otp29_unzip_zip.sexp` then proves the
original fixed-input `unzip_zip/2` law. In an isolated copy of that lead HEAD
with only the new guard rule added, both host and native checkers accepted the
scoped original fixture and a fresh OTP 29 translation via
`Shen/scripts/verify_original_unzip_zip.exs`; both rejected the false
equality-to-inequality mutation. The lead-rule-dependent tests automatically
skip on older checkers rather than duplicate those existing rules.

The original translated `pair_list` also supports a checked tail-guard
derivation. `pair-list-predicate-tail` accepts only the exact three-clause
shape: nil returns true, a cons with a two-field tuple head directly tail-calls
the same predicate on its tail, and the catch-all returns false. It requires
a checked true return for the original pair-headed cons. Tests reject a false
guard, a false claimed tail, a changed recursive argument, a true-returning
cons clause, and a guard on that clause. It does not depend on an unzip return.
