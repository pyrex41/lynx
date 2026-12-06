# Trust card: production Shen certificate checker

Status: analysis and documentation for lane B of R1 wave 1. Base `ae45b121`.

**This is not a soundness proof.** It records what the shipped checker
dispatches, what each dispatched form delegates to, and what in the repository
supports or fails to support each link. Nothing here establishes that an
accepted certificate implies that a law holds under the runtime model. The
README states the same limit: the new checker's soundness "has not itself been
mechanically proved" (`Shen/README.md`, "Trust boundary").

Machine check: `python3 Shen/evaluation/check_trust_card.py`. It parses the
Shen sources listed in `Shen/scripts/runner.py`, follows calls from the
production entry `sd.main` (`shen/driver.shen`), and extracts every proof tag
the dispatching rules accept. It fails if this card omits a dispatched form,
names one the parser does not find, or lists a disabled rule that is reachable.

Companion check: `python3 Shen/evaluation/check_verified_forms.py`. It takes the
`verified` rows of `Shen/evaluation/ledger-29.json`, reads each row's
certificate, and fails if any certificate form it uses is not `trusted` in this
card. It reads the card with the same parser as `check_trust_card.py`, so the
two cannot disagree about the card's shape. Run `check_trust_card.py` first: it
guarantees the card covers every dispatched form, which is what makes an
unlisted identifier in a certificate an argument constructor rather than an
uncatalogued dispatch head.

## Floor coverage

The 125 distinct certificate forms in this card are 117 fully trusted and 8
open (`and-elim`, `cases-erlang-exact-equality`, `cases-erlang-order`,
`cases-integer-relation`, `erlang-order-le-trans`, `erlang-order-swap`,
`exists-pair-evaluate`, `use-combined-measure`). The 39-law reproducible floor
uses 89 of the 125 forms and none of the 8 open ones.

That is a statement about the floor, not the checker: a new certificate can
still reach an open form. It does mean the published parity floor does not
depend on any form this card cannot characterise.

## Dispatch structure

`sd.main` → `sd.run` → `sk.verify` → `sk.rule` (`shen/kernel.shen`).

- `sk.rule` routes effectful files to `sk.sequential-rule`; laws that dispatch
  go to `sk.apply-rule`; all others go to `sk.pure-rule`.
- `sj.derive-scoped` (`shen/return_judgment.shen`) is the return-judgment
  derivation. `sk.pure-rule` and `sk.apply-rule` delegate to it for the
  scoped fragment.
- `sk.closed-root-law` (`shen/reaches.shen`) is a separate closed-root branch.
  It runs `sd.deadlock-witness` first, then `sk.closed-root-dispatch`, then
  `sk.root-law-check`. It dispatches the `reaches:` and `ensures:` forms.

Status key:

- `checked`: acceptance follows from executing the evaluator on the actual law,
  and the repo records an argument for that evaluator. **No form in this card
  has that status**: no executable evaluator is proved correct in the
  repository.
- `trusted`: acceptance relies on an unproved executable component (the Shen
  evaluator, `sj`/`sr`/`ss` helpers, or the Shen/JIT runtime). Lean models may
  exist, but no in-repo theorem links the shipped Shen code to them.
- `open`: no test, proof, or evaluation artifact in the repository names the
  form, beyond the Shen clause itself.

## Certificate forms

All 138 (form, rule) pairs reachable from `sd.main`. Delegation is to the
named helpers in the cited file. Lean hits are model-level theorems and do not
upgrade status to `checked`.

| Form | Rule | Status | Checks | Delegates to |
| --- | --- | --- | --- | --- |
| `normalize` | `sk.sequential-rule` | trusted | Expectation normalizes to `true` in the sequential evaluator | `ss.*`, `sr.eval-call` (`shen/sequential.shen`, `shen/runtime.shen`) |
| `vacuous` | `sk.sequential-rule` | trusted | Requirement is unsatisfiable on the actual law | `ss.*` (`shen/sequential.shen`) |
| `apply-normalize` | `sk.sequential-rule` | trusted | Normalization after applying a checked callback | `ss.*` (`shen/sequential.shen`) |
| `all-dictionary-orders` | `sk.sequential-rule` | trusted | Dictionary result under every enumeration order | `ss.helper-orders` (`shen/sequential.shen`); Lean `ShenDictionaryOrders` is model-level |
| `dictionary-roundtrip erase_get` | `sk.sequential-rule` | trusted | Erase-then-get roundtrip on dictionary keys | `dictionary_certificate.shen`; Lean `ShenDictionaryRoundtrip` is model-level |
| `dictionary-roundtrip put_get` | `sk.sequential-rule` | trusted | Put-then-get roundtrip on dictionary keys | `dictionary_certificate.shen`; Lean `ShenDictionaryRoundtrip` is model-level |
| `normalize` | `sk.pure-rule` | trusted | Expectation normalizes to `true` on the pure evaluator | `sr.eval-call`, `sr.*` (`shen/runtime.shen`) |
| `vacuous` | `sk.pure-rule` | trusted | Requirement unsatisfiable on the actual law | `sr.*` (`shen/runtime.shen`) |
| `use` | `sk.pure-rule` | trusted | Prior checked theorem with identical helper identities and arity | `sk.helper-dispatches`, prior-theorem table (`shen/kernel.shen`) |
| `returns` | `sk.pure-rule` | trusted | Call returns the stated value | return judgment `sj.*` (`shen/return_judgment.shen`) |
| `cases-integer` | `sk.pure-rule` | trusted | Integer/noninteger case split on a parameter | `sr.integer-status` (`shen/numeric.shen`) |
| `cases-integer-bound` | `sk.pure-rule` | trusted | Case split with an integer bound | `sn.*` (`shen/numeric.shen`) |
| `cases-integer-expression-relation` | `sk.pure-rule` | trusted | Case split on an integer expression relation | `sn.*` (`shen/numeric.shen`) |
| `cases-integer-parity` | `sk.pure-rule` | trusted | Case split on integer parity | `sn.*` (`shen/numeric.shen`) |
| `cases-integer-sign` | `sk.pure-rule` | trusted | Case split on integer sign | `sn.*` (`shen/numeric.shen`) |
| `cases-remainder-bound` | `sk.pure-rule` | trusted | Case split on remainder bounds | `sn.*` (`shen/numeric.shen`) |
| `cases-atom` | `sk.pure-rule` | trusted | Case split on atom value | `sr.*` (`shen/runtime.shen`) |
| `cases-bitstring` | `sk.pure-rule` | trusted | Case split on bitstring value | `sr.*` (`shen/runtime.shen`); partial coverage per README |
| `cases-float` | `sk.pure-rule` | trusted | Case split on float value | `sr.*`; partial coverage per README |
| `cases-list` | `sk.pure-rule` | trusted | Nil/cons case split on a list | `sr.*` (`shen/runtime.shen`) |
| `cases-tuple` | `sk.pure-rule` | trusted | Case split on tuple shape | `sr.*` (`shen/runtime.shen`) |
| `cases-map` | `sk.pure-rule` | trusted | Exact atom-key-set split on an unrefined parameter, with fresh value binders; complement is not that exact key set, not a partial-map mismatch | `sk.map-branches`, `sk.map-field-arguments`, `sk.rule` (`shen/kernel.shen`) |
| `induct-list` | `sk.pure-rule` | trusted | Structural list induction | `sr.*`; Lean `ShenSubtermInduction` is model-level |
| `induct-list-field` | `sk.pure-rule` | trusted | Induction over a list field of a term | `sr.*`; Lean `ShenSubtermInduction` is model-level |
| `induct-paired-list` | `sk.pure-rule` | trusted | Induction over paired lists | `sr.*` |
| `all-map-orders` | `sk.pure-rule` | trusted | Result under every enumeration of a map | `sr.*`; Lean `MapEntries` is model-level |
| `apply-map-list` | `sk.apply-rule` | trusted | Map-list application of a checked callback | `sk.helper-dispatches` (`shen/kernel.shen`); Lean `ShenApplyMapListJson` is model-level |
| `apply-normalize` | `sk.apply-rule` | trusted | Normalization after applying a callback | `sk.*` (`shen/kernel.shen`) |
| `apply-returns` | `sk.apply-rule` | trusted | Applied callback returns the stated value | return judgment `sj.*` |
| `apply-returns-checked` | `sk.apply-rule` | trusted | Applied callback return checked against the callback's own theorem | return judgment `sj.*`; prior-theorem table |
| `apply-returns-pure` | `sk.apply-rule` | trusted | Applied callback return on a pure callback | return judgment `sj.*` |
| `apply-vacuous` | `sk.apply-rule` | trusted | Vacuous requirement after applying a callback | `sk.*` (`shen/kernel.shen`) |
| `cases-list` | `sk.apply-rule` | trusted | Nil/cons split over applied callback results | `sk.*` |
| `all-map-orders` | `sk.apply-rule` | trusted | Applied callback under every map enumeration | `sk.*`; Lean `MapEntries` is model-level |
| `and-elim` | `sj.derive-scoped` | open | Conjunction elimination in the return judgment | `sj.derive` (`shen/return_judgment.shen:492`); no test, proof, or Lean artifact |
| `and-intro` | `sj.derive-scoped` | trusted | Conjunction introduction | `sj.derive` (`shen/return_judgment.shen`); Lean `ShenScopedReturnFacts` model-level |
| `and-left` | `sj.derive-scoped` | trusted | Left conjunct projection | `sj.derive` (`shen/return_judgment.shen`) |
| `and-right` | `sj.derive-scoped` | trusted | Right conjunct projection | `sj.derive` (`shen/return_judgment.shen`) |
| `andalso-part` | `sj.derive-scoped` | trusted | `andalso` partial evaluation | `sj.derive` (`shen/return_judgment.shen`) |
| `andalso-path` | `sj.derive-scoped` | trusted | `andalso` path split | `sj.derive` |
| `andalso-right-bind` | `sj.derive-scoped` | trusted | `andalso` right-hand bind | `sj.derive` |
| `apply` | `sj.derive-scoped` | trusted | Apply a checked callback in the return judgment | `sj.derive`, prior-theorem table |
| `cases-erlang-exact-equality` | `sj.derive-scoped` | open | Case split on exact Erlang equality | `sj.derive` (`shen/return_judgment.shen`); no test, proof, or Lean artifact |
| `cases-erlang-inequality` | `sj.derive-scoped` | trusted | Case split on Erlang inequality | `sj.derive`; `sr.*` |
| `cases-erlang-order` | `sj.derive-scoped` | open | Case split on Erlang term order | `sj.derive` (`shen/return_judgment.shen`); the only Lean mention is a comment in `Lean/Lynx/Shen/ScopedReturnFacts.lean`, not a theorem |
| `cases-integer` | `sj.derive-scoped` | trusted | Integer case split | `sj.derive`; `sn.*` (`shen/numeric.shen`) |
| `cases-integer-bound` | `sj.derive-scoped` | trusted | Integer case split with bound | `sj.derive`; `sn.*` |
| `cases-integer-expression-relation` | `sj.derive-scoped` | trusted | Integer expression relation split | `sj.derive`; `sn.*` |
| `cases-integer-order` | `sj.derive-scoped` | trusted | Integer order split | `sj.derive`; `sn.*` |
| `cases-integer-parity` | `sj.derive-scoped` | trusted | Integer parity split | `sj.derive`; `sn.*` |
| `cases-integer-relation` | `sj.derive-scoped` | open | Integer relation split | `sj.derive` (`shen/return_judgment.shen`); no test, proof, or Lean artifact |
| `cases-list` | `sj.derive-scoped` | trusted | List case split | `sj.derive`; `sr.*` |
| `cases-pair` | `sj.derive-scoped` | trusted | Pair case split | `sj.derive`; `sr.*` |
| `contradict-boolean` | `sj.derive-scoped` | trusted | Contradiction from a boolean fact | `sj.derive`; `sr.*` |
| `deterministic-return` | `sj.derive-scoped` | trusted | Determinism of a source-validated initializer; never equates callback returns (`return_judgment.shen`) | `sj.derive`; `sr.*` |
| `enumerate-byte` | `sj.derive-scoped` | trusted | Byte enumeration | `sj.derive`; Lean `ShenBytePatternBridge` is model-level |
| `erlang-order-le-trans` | `sj.derive-scoped` | open | Transitivity of Erlang term order | `sj.derive` (`shen/return_judgment.shen`); no test, proof, or Lean artifact |
| `erlang-order-swap` | `sj.derive-scoped` | open | Swap of Erlang order arguments | `sj.derive` (`shen/return_judgment.shen:697`); no test, proof, or Lean artifact |
| `evaluate` | `sj.derive-scoped` | trusted | Symbolic evaluation of a return fact | `sj.eval-context`, `sr.eval-call-with-facts` (`shen/return_judgment.shen`, `shen/runtime.shen`) |
| `evaluate-integer-normalized` | `sj.derive-scoped` | trusted | Evaluation of an integer-normalized return | `sj.eval-context`; `sn.*` |
| `evaluate-known` | `sj.derive-scoped` | trusted | Evaluation of a known return fact | `sj.eval-context`; `sr.*` |
| `evaluate-with` | `sj.derive-scoped` | trusted | Evaluation with facts in scope | `sj.eval-context`; `sr.*` |
| `exists-elim` | `sj.derive-scoped` | trusted | Existential elimination | `sj.derive` |
| `exists-evaluate` | `sj.derive-scoped` | trusted | Existential witness by evaluation | `sj.derive`; `sr.*` |
| `exists-init4-equal` | `sj.derive-scoped` | trusted | Existential over `init4` equality | `sj.derive` |
| `exists-integer-elim` | `sj.derive-scoped` | trusted | Existential integer elimination | `sj.derive`; `sn.*` |
| `exists-integer-evaluate` | `sj.derive-scoped` | trusted | Existential integer by evaluation | `sj.derive`; `sn.*` |
| `exists-integer-intro` | `sj.derive-scoped` | trusted | Existential integer introduction | `sj.derive`; `sn.*` |
| `exists-intrinsic-equal` | `sj.derive-scoped` | trusted | Existential intrinsic equality | `sj.derive` |
| `exists-intro` | `sj.derive-scoped` | trusted | Existential introduction | `sj.derive` |
| `exists-nonnegative-integer-elim` | `sj.derive-scoped` | trusted | Existential nonnegative integer elimination | `sj.derive`; `sn.*` |
| `exists-nonnegative-integer-intro` | `sj.derive-scoped` | trusted | Existential nonnegative integer introduction | `sj.derive`; `sn.*` |
| `exists-pair-evaluate` | `sj.derive-scoped` | open | Existential over a pair by evaluation | `sj.derive` (`shen/return_judgment.shen`); no test, proof, or Lean artifact |
| `exists-reverse-equal` | `sj.derive-scoped` | trusted | Existential reverse equality | `sj.derive`; `sr.*` |
| `factor-sum` | `sj.derive-scoped` | trusted | Factorization of a sum | `sj.derive`; `sn.*` |
| `follow-split-merge` | `sj.derive-scoped` | trusted | Sort follows split and merge using checked `=<` facts | `ssort.prove` (`shen/sort_pipeline.shen`, `shen/sort_certificate.shen`); Lean sort proofs are model-level |
| `forall-elim` | `sj.derive-scoped` | trusted | Universal elimination | `sj.derive` |
| `forall-elim-many` | `sj.derive-scoped` | trusted | Multi-instance universal elimination | `sj.derive` |
| `forall-integer-elim` | `sj.derive-scoped` | trusted | Universal integer elimination | `sj.derive`; `sn.*` |
| `forall-integer-intro` | `sj.derive-scoped` | trusted | Universal integer introduction | `sj.derive`; `sn.*` |
| `forall-intro` | `sj.derive-scoped` | trusted | Universal introduction | `sj.derive` |
| `forall-nonnegative-integer-elim` | `sj.derive-scoped` | trusted | Universal nonnegative integer elimination | `sj.derive`; `sn.*` |
| `forall-nonnegative-integer-intro` | `sj.derive-scoped` | trusted | Universal nonnegative integer introduction | `sj.derive`; `sn.*` |
| `forall-nonpositive-integer-elim` | `sj.derive-scoped` | trusted | Universal nonpositive integer elimination | `sj.derive`; `sn.*` |
| `forall-nonpositive-integer-intro` | `sj.derive-scoped` | trusted | Universal nonpositive integer introduction | `sj.derive`; `sn.*` |
| `hypothesis` | `sj.derive-scoped` | trusted | Use of a scoped hypothesis | `sj.derive` |
| `induct-binary` | `sj.derive-scoped` | trusted | Induction over binary | `sj.derive`; Lean `ShenBitstringInduction` is model-level |
| `induct-list` | `sj.derive-scoped` | trusted | Structural list induction in return judgment | `sj.derive`; Lean `ShenSubtermInduction` is model-level |
| `induct-nonnegative-integer` | `sj.derive-scoped` | trusted | Induction over nonnegative integers | `sj.derive`; `sn.*` |
| `induct-nonnegative-integer-from-two` | `sj.derive-scoped` | trusted | Induction over integers from two | `sj.derive`; `sn.*` |
| `induct-nonnegative-integer-from-two-strong` | `sj.derive-scoped` | trusted | Strong induction from two | `sj.derive`; `sn.*` |
| `induct-nonnegative-integer-strong` | `sj.derive-scoped` | trusted | Strong nonnegative induction | `sj.derive`; `sn.*` |
| `induct-nonpositive-integer` | `sj.derive-scoped` | trusted | Induction over nonpositive integers | `sj.derive`; `sn.*` |
| `induct-positive-pair` | `sj.derive-scoped` | trusted | Induction over positive pairs | `sj.derive` |
| `intro` | `sj.derive-scoped` | trusted | Introduction rule | `sj.derive` |
| `length-at-equal-index` | `sj.derive-scoped` | trusted | List length at equal index | `sj.derive`; `sr.*`; Lean `ShenReturnListLength` is model-level |
| `length-cons-below-one` | `sj.derive-scoped` | trusted | Length of cons below one | `sj.derive`; `sr.*` |
| `length-cons-tail` | `sj.derive-scoped` | trusted | Length of cons tail | `sj.derive`; `sr.*` |
| `length-empty-contradiction` | `sj.derive-scoped` | trusted | Contradiction on empty list length | `sj.derive` |
| `length-nonlist-contradiction` | `sj.derive-scoped` | trusted | Contradiction on nonlist length | `sj.derive` |
| `length-results-equal` | `sj.derive-scoped` | trusted | Equal result lengths | `sj.derive`; Lean `ShenReturnListLength` is model-level |
| `list-predicate-tail` | `sj.derive-scoped` | trusted | List predicate on tail | `sj.derive` |
| `local-forward-back` | `sj.derive-scoped` | trusted | Forward and back local reasoning | `sj.derive` |
| `member-cases` | `sj.derive-scoped` | trusted | Member case split | `sj.derive` |
| `normalize-return` | `sj.derive-scoped` | trusted | Return normalization | `sj.derive`; `sj.normalize-fact` |
| `pair-list-predicate-tail` | `sj.derive-scoped` | trusted | Pair list predicate on tail | `sj.derive` |
| `quotient-induction` | `sj.derive-scoped` | trusted | Digits/undigits quotient induction with strictly smaller quotient | `sj.quotient-round-trip?` (`shen/return_judgment.shen:1020`); Lean `ShenQuotientInduction` is model-level |
| `required-bind` | `sj.derive-scoped` | trusted | Required bind | `sj.derive` |
| `required-bind-pair` | `sj.derive-scoped` | trusted | Required pair bind | `sj.derive` |
| `required-call` | `sj.derive-scoped` | trusted | Required call | `sj.derive` |
| `required-tail-branches` | `sj.derive-scoped` | trusted | Required tail branches | `sj.derive` |
| `reverse-append-order` | `sj.derive-scoped` | trusted | Reverse-append order | `sj.derive` |
| `reverse-append-tail` | `sj.derive-scoped` | trusted | Reverse-append tail | `sj.derive` |
| `reverse-empty-involution` | `sj.derive-scoped` | trusted | Reverse of empty is involutive | `sj.derive` |
| `reverse-empty-length` | `sj.derive-scoped` | trusted | Reverse of empty has length zero | `sj.derive` |
| `reverse-single-tail` | `sj.derive-scoped` | trusted | Reverse single tail | `sj.derive` |
| `rewrite-integer` | `sj.derive-scoped` | trusted | Integer rewrite | `sj.derive`; `sn.*` |
| `use-combined-measure` | `sj.derive-scoped` | open | Use under a combined measure | `sj.derive` (`shen/return_judgment.shen`); no test, proof, or Lean artifact |
| `use-induction-hypothesis` | `sj.derive-scoped` | trusted | Use of induction hypothesis | `sj.derive` |
| `use-positive-pair-induction` | `sj.derive-scoped` | trusted | Use of positive-pair induction | `sj.derive` |
| `use-strong-induction-hypothesis` | `sj.derive-scoped` | trusted | Use of strong induction hypothesis | `sj.derive` |
| `vacuous` | `sj.derive-scoped` | trusted | Vacuous requirement in return judgment | `sj.derive` |
| `with-append-length` | `sj.derive-scoped` | trusted | With append length | `sj.derive`; Lean `ShenReturnListLength` is model-level |
| `with-aux` | `sj.derive-scoped` | trusted | Auxiliary scoped theorem | `sj.derive` |
| `with-binary` | `sj.derive-scoped` | trusted | Scoped binary | `sj.derive` |
| `with-equal-guard-lengths` | `sj.derive-scoped` | trusted | Scoped equal guard lengths | `sj.derive` |
| `with-fact` | `sj.derive-scoped` | trusted | Scoped fact | `sj.derive` |
| `with-integer` | `sj.derive-scoped` | trusted | Scoped integer | `sj.derive`; `sn.*` |
| `with-length-result` | `sj.derive-scoped` | trusted | Scoped length result | `sj.derive` |
| `with-list-length` | `sj.derive-scoped` | trusted | Scoped list length | `sj.derive` |
| `with-scoped-aux` | `sj.derive-scoped` | trusted | Scoped auxiliary | `sj.derive` |
| `single-root-replay` | `sk.root-law-proof` | trusted | Exact terminal replay of one closed root process establishes `reaches:` | `cr.replay`, `cc.start` (`shen/concurrent.shen`, `shen/reaches.shen`); Lean `ShenSingleRootReplay` covers the decoded model only; shipped reader correspondence has executable tests |
| `single-root-all-runs` | `sk.root-law-proof` | trusted | Closed root `expects:` holds on all runs of one-process send/receive | `cr.replay` (`shen/concurrent.shen`); Lean `ShenSingleRootAllRuns` model-level |
| `zero-timer-roundtrip` | `sk.root-law-proof` | trusted | Zero-timer roundtrip in the closed root | `cr.replay` (`shen/concurrent.shen`); Lean `ShenZeroTimerRoundtrip` model-level |
| `closed-root-vacuous` | `sk.root-guarded-proof` | trusted | Closed root vacuous under guard | `sk.root-law-check` (`shen/reaches.shen`); Lean `GuardedClosedReaches` model-level |
| `spawn-send-replay` | `sk.spawn-law-result` | trusted | Root spawns one child that sends an atom to the receive pattern | `sk.spawn-*` (`shen/spawn_certificate.shen`); Lean `SpawnSendAllRuns` model-level |
| `spawn-send-all-runs` | `sk.spawn-law-result` | trusted | Same, under all runs | `sk.spawn-*` (`shen/spawn_certificate.shen`); Lean `SpawnSendAllRuns` model-level |
| `closed-root-vacuous` | `sk.spawn-guarded-result` | trusted | Closed spawn vacuous under guard | `sk.spawn-*` (`shen/spawn_certificate.shen`) |

Notes on the table:

- Every row whose Lean column says "model-level" has a theorem about a Lean
  model or decoded fragment. None of those theorems names `sd.main`, `sk.rule`,
  or a Shen definition, and `Lean/Lynx/Shen/` and `Lean/LynxTest/Shen*.lean`
  contain no reference to `kernel.shen` or `sk.verify`. The one explicit
  statement is `LynxTest/ShenSequentFragment.lean`: "not a theorem about Shen
  or about generated code."
- The `trusted` label does not mean "believed sound". It means the repo does
  not supply an argument that the Shen executable equals the logical rule.
- `closed-root-vacuous` is listed for both `sk.root-guarded-proof` and
  `sk.spawn-guarded-result`. They are two distinct dispatch sites with the same
  tag.

## Trusted base

Each item lists the files and whether the repo contains a proof or audit.

| Component | Files | Proof or audit in repo |
| --- | --- | --- |
| Original Lynx translation (frontend) | `lib/lynx/translation.ex`, `src/lynx_core_to_leanj.erl` | Unit tests in `test/lynx/core_to_leanj_test.exs`; translation fixtures under `test/fixtures/translations/`. Not proved. |
| Data transport (JSON) | `Shen/scripts/runner.py`, `shen/codec.shen`, `shen/driver.shen` (`lj.decode-json`) | Shen tests under `Shen/tests/`. Not proved. |
| Shen compiler and runtime (Shen/JIT 0.13, kernel 43.7) | pinned in `Shen/toolchains.json` | External. Not proved in repo. |
| Ported runtime and normalizer | `shen/runtime.shen`, `shen/terms.shen`, `shen/logic.shen`, `shen/numeric.shen`, `shen/control.shen` | Partial Lean models (`Lean/Lynx/Shen/*`); no in-repo proof that the Shen code implements them. |
| Fixed certificate kernel | `shen/kernel.shen` (`sk.rule`, `sk.verify`, `sk.closed-root-*`) | No proof. `Shen/tests/` exercises it. |
| Return-judgment checker | `shen/return_judgment.shen` (`sj.derive`, `sj.derive-scoped`) | No proof. Lean `ScopedReturnFacts` is a model. |
| Sequential checker | `shen/sequential.shen` (`ss.*`) | No proof. Lean `ShenSequentialApply` is a model. |
| Concurrency replay | `shen/concurrent.shen` (`cr.replay`, `cc.*`), `shen/reaches.shen` | Lean `ShenSingleRoot*`, `ShenZeroTimerRoundtrip`, `ShenConcurrent*` are models. Shen replay not proved. |
| Spawn certificates | `shen/spawn_certificate.shen` | Lean `SpawnSendAllRuns` is a model. Shen code not proved. |
| Dictionary certificates | `shen/dictionary_certificate.shen` | Lean `ShenDictionaryRoundtrip`, `ShenDictionaryOrders` are models. |
| Sort pipeline (reached through `follow-split-merge`) | `shen/sort_pipeline.shen`, `shen/sort_certificate.shen` | Lean `ShenSortOrder` is a model. Shen code not proved. |
| Native checker build chain | `Shen/scripts/bootstrap.py`, Yggdrasil, native builder, `checker.json` metadata | `bootstrap.py` checks archive hashes and the Yggdrasil revision. No soundness proof. |
| Step decoder and replay drivers | `shen/step_decoder_*.shen`, `shen/replay_driver_*.shen`, `shen/single_root_replay*.shen`, `shen/field_helper_*.shen` | Tests under `Shen/tests/`. Lean `ShenReplayDriverCoverage`, `ShenStepClassification` are models. |

Audits that exist: the Lean axiom audit (`Lean/LynxTest/ProofAudit.lean`,
`checkDeclaration`, standard axioms only) is applied to 5 test modules that
call `#print axioms`. Those audits check the Lean models, not the Shen
evaluator. `Shen/GENERATED_SOURCE_AUDIT.md` covers the generated
single-root source, not the general evaluator.

## Production rules that are not certificate forms

Listed as the entries the checker accepts but that do not dispatch a certificate
tag:

| Rule | Status | Role |
| --- | --- | --- |
| `sd.deadlock-witness` | trusted | Runs before `sk.closed-root-dispatch` on the closed-root branch. Rejects a deadlocked root. Shen code only; no proof. |
| `sk.closed-root-dispatch` | trusted | Validates the request JSON, version `1.0`, command `verify`, and empty options. Shen code only; no proof. |
| `sk.root-law-check` | trusted | Validates `reaches:`/`ensures:` laws against their certificates. Shen code only; no proof. |
| `sk.verify-laws` | trusted | Iterates over laws and certificates; enforces exact coverage. Shen code only; no proof. |
| `sk.verify-ensures` | trusted | Verifies `ensures:` laws. Shen code only; no proof. |
| `ssort.prove` | trusted | Called from `follow-split-merge` in `sj.derive-scoped`. It is a certificate sub-checker, so its acceptance is part of that form. Shen code only; no proof. |
| `sj.quotient-round-trip?` | trusted | Called from `quotient-induction`. Shen code only; no proof. |

## Disabled or experimental

Items below are either present in source but not reachable from `sd.main`, or
explicitly marked experimental in the README or source. They are not production
checkers.

| Rule | Status | Evidence |
| --- | --- | --- |
| `scx.candidate` | experimental, not loaded | `shen/self_kill_candidate_probe.shen`, not in `scripts/runner.py` `MODULES`. README: "the generated Shen probe selects a candidate; complete JSON-to-runtime correspondence and production admission remain open." |
| `scx.single-snapshot` | experimental, not loaded | `shen/self_kill_single_generated.shen`, not in `MODULES`. |
| `scx.single-candidate` | experimental, not loaded | `shen/self_kill_single_wrapper.shen`, not in `MODULES`. |
| `scx.source-compare` | experimental, not loaded | `shen/self_kill_source_compare.shen`, not in `MODULES`. |
| `sk.exact-transport` | experimental, not loaded | `shen/self_kill_exact_probe.shen`, not in `MODULES`. |

Also not in `scripts/runner.py` `MODULES`: the `exception_token_*` and
`core_value_arity_*` files. They redefine names that production also defines
(for example `sc.exception!` in `shen/control.shen` and `sr.after-bind` in
`shen/runtime.shen`), so they are not listed as disabled by name. The production
definitions are the ones that run.

Concurrency beyond the single-root and spawn-send fragments is not supported.
README: "General process races, positive timer semantics, and an end-to-end
proof linking the shipped checker to the runtime model remain open." The
generated two-worker example is not admitted by the Shen checker.

The loaded-but-undispatched `shen/` files (for example `single_root_probe.shen`)
are part of `MODULES`, but the checker's reachability from `sd.main` does not
include every one of their defines. Only the defines reached from a dispatching
rule are production. This is checked by `check_trust_card.py`, which fails if a
listed disabled entry is reachable.

## Gaps before `accepted(request) -> law holds under the runtime model` can be claimed

These must close before any statement of that form. Each is a concrete,
repository-visible gap.

1. **No soundness proof of the fixed checker.** `shen/kernel.shen`,
   `shen/return_judgment.shen`, `shen/sequential.shen`, and `shen/concurrent.shen`
   are executable Shen code. The README says their soundness "has not itself
   been mechanically proved." Lean models exist, but no theorem names the Shen
   definitions.
2. **Lean models are not linked to the shipped code.** `LynxTest/ShenSequentFragment.lean`
   says it is "not a theorem about Shen or about generated code." No theorem
   connects `sk.rule`, `sj.derive-scoped`, `cr.replay`, or `ssort.prove` to a
   Lean definition.
3. **Eight `sj.derive-scoped` forms are `open`.** `and-elim`,
   `cases-erlang-exact-equality`, `cases-erlang-order`, `cases-integer-relation`,
   `erlang-order-le-trans`, `erlang-order-swap`, `exists-pair-evaluate`,
   `use-combined-measure` have no test, proof, or Lean theorem. `cases-erlang-order`
   has only a comment in `Lean/Lynx/Shen/ScopedReturnFacts.lean`. Each has a Shen
   clause in `shen/return_judgment.shen` and nothing else that exercises it.
4. **Evaluator and numeric engine unproved.** `sr.*`, `sn.*`, `ss.*`, `sj.*`
   are not proved correct. The sequential evaluator is fuel-bounded: `ss.call`
   returns `[blocked "fuel-exhausted"]` when fuel reaches zero
   (`shen/sequential.shen`, line 126), and `ss.helper-orders` starts at fuel
   1000 (line 434). Exhaustion is fail-closed. Nothing in the repo proves that
   the budget is sufficient for any admitted law, or that the fuel discipline is
   sound.
5. **Concurrency coverage is per-program.** Only the single-root and
   spawn-send fragments are admitted. The README says general races, positive
   timer semantics, and an end-to-end correspondence remain open.
6. **Native build chain and metadata.** Verification also relies on Yggdrasil,
   the native builder, and `checker.json` metadata. The runner checks coverage,
   source hashes, and binary metadata, but this is not a proof.
7. **Frontend translation.** `lib/lynx/translation.ex` and
   `src/lynx_core_to_leanj.erl` are not proved to preserve the Core semantics.
   Only fixtures and unit tests cover them.
8. **Runtime model vs. Erlang/OTP.** The Lean runtime model is not proved
   faithful to OTP for the BIFs it covers. `Lean/modules.json` is static metadata
   and does not declare BIFs implemented in Shen (`Shen/README.md`).

## Explicit non-claims

- This card is not a soundness proof of the Shen checker.
- It does not claim that any production form is `checked`. Under the status
  key, all dispatched forms are `trusted` or `open`.
- It does not claim that an accepted certificate implies that the law holds
  under the runtime model.
- "Lean model-level" means a Lean theorem about a Lean model. It is not
  evidence that the Shen code implements that model.
- Test presence means exercise, not verification.
- The `open` label means no artifact in the repo supports the form. It does
  not mean the form is wrong.
- Counts are reachable from `sd.main` at the parser's granularity. They are not
  a count of proof-theoretic rules.
