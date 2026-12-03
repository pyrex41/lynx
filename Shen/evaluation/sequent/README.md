# Shen sequent certificate experiment

This experiment uses Shen's `datatype` rules on the host and checks explicit
derivation trees with generated ordinary Shen code in the native image.
Production law verification still uses the existing checker.

- [Native capability probes](native-capability.md) explain why the pinned
  Yggdrasil build retains Shen-YACC but cannot directly ship the custom
  `datatype` typechecking path under the existing eval-free guards.
- [Generated checker reproduction](compile_rules_notes.md) runs the combined
  Shen-YACC parser and derivation checker on host and native, and compares the
  overlapping rules with the host typechecker on 234 closed goal/proof pairs.
- [Lean model](../../../Lean/LynxTest/ShenSequentFragment.lean) proves that a
  finite checker accepts exactly the derivations of its modeled rules. It
  does not verify the Shen generator or the compiled executable.
- [Live even/odd bridge](parity_bridge_notes.md) routes implication and
  conjunction introduction and hypothesis lookup through generated rules.
  The unchanged example passes on the pinned host and its false base-case
  mutation is rejected. Induction and evaluation still use the existing
  return checker for the exact goal and context of each leaf.

## Parser diagnostics

`cases.json` is a standalone malformed-input corpus for comparing the current
inert parser with the actual Shen-YACC grammar/parser. It covers unknown
constructors, trailing input, truncated trees, wrong arity, quotation, and
multiline source ranges.

Run `python3 Shen/evaluation/sequent/compare_grammar.py` with the pinned host
installed, or pass `--host` explicitly. It compares the existing unprocessed
reader's single-form check with the additional Shen-YACC grammar, before
either checker verifies a proof.

On Shen/JIT 0.13, both rejected the extra form and truncated input. The
reader accepted the four other cases as data, while the grammar rejected
them as invalid proofs. Those four grammar errors were all `parse failure`,
without source ranges. The grammar therefore improves early structural
validation but does not yet provide specific constructor or arity diagnostics.
The separate grammar tests check that a certificate shaped like a `set`
call cannot change a sentinel.

## Security boundary

Inputs in this corpus are syntax text, not programs to evaluate. A parser
checker must not execute semantic actions based on a user-controlled token:
constructor recognition and arity checking must be data-only, and rejection
must happen before any action dispatch. Where the grammar framework makes it
possible, test this with an action that increments a sentinel and assert the
sentinel stays unchanged for every malformed case. Keep raw input and ranges
so diagnostic offsets can be checked without reparsing normalized text.

## Comparison record template

For each case record parser name/revision, accept or reject, diagnostic class,
message, and start/end line-column (or byte offsets with the encoding stated).
Do not normalize away different error locations. Treat differences as
observations until the grammar's intended behavior is established.
