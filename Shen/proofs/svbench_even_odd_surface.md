# Scratch surface proposal: `svbench_even_odd`

This is a source-notation experiment only; it does not change the Shen reader,
certificate grammar, kernel, or proof judgment.

## Fixture

`svbench_even_odd.sexp` is 674 lines / 34,183 bytes. Its repeated bulk is
mostly the four parity facts and their repeated conjunction projections inside
the two parity branches of the induction. A surface layer should remove that
visual repetition while leaving the checker with precisely the same proposition
and proof tree.

## Candidate notation

Use lexical proposition bindings, not theorem-like assumptions:

```lisp
(with-prop even-odd-facts
  (forall-nonnegative-integer "x"
    (and
      (implies (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
               (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "0")))
      (and
        (implies (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                 (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "1")))
        (and
          (implies (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
                   (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "1")))
          (implies (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                   (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "0")))))))
  ...body...)
```

Within that lexical scope, `(prop even-odd-facts)` means the *syntax tree*
bound above. It does not add a proposition to the proof context. A deterministic
elaborator resolves lexical names, substitutes the stored AST, and emits only
the existing certificate constructors. The ordinary checker then validates
the expanded certificate against the original theorem, including every
`forall`, implication, return fact, witness, and proof step. Unbound names,
duplicate bindings, recursive bindings, and wrong-kind references must reject.
Names are lexically scoped and cannot shadow proof variables or alter
`ev-var` binding. No textual substitution, regex evaluator, or name-based
shortcut belongs in the acceptance path.

This permits reuse of a proposition schema, not a proof. In particular, there
is no `(have ...)`, no named fact that bypasses `hypothesis`/`apply`, and no
trusted alias rule. A later proof-name feature would need a separate explicit
proof-term binding with the same expand-then-check discipline.

## Shape of an induction branch

The repeated branch goal/projection scaffolding could then be presented as:

```lisp
(with-prop even-odd-facts (forall-nonnegative-integer "x" ...four facts...)
  (induct-nonnegative-integer-from-two "k"
    ...base proofs...
    (cases-integer-parity "k"
      (and-intro
        (intro
          (evaluate-with
            (returns "Elixir.SVBench.EvenOddTest" "even?"
                     ((ev-add (ev-var "k") (ev-int "-1"))) (ev-int "0"))
            (apply
              (returns "Erlang.erlang" "rem"
                       ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                       (ev-int "1"))
              (and-right (prop even-odd-facts)
                (and-right (prop even-odd-facts)
                  (and-right (prop even-odd-facts)
                    (use-induction-hypothesis
                      (ev-add (ev-var "k") (ev-int "-1"))))))
              (evaluate)))
        ...remaining parity subgoals...))))
```

The abbreviated snippet is illustrative, not a replacement certificate and not
a claim that this one branch proves the full theorem. Each proposition
occurrence expands in place; conjunction projections remain explicit and
checked. For additional reduction, a structural proof combinator could share
the repeated projection *term*, but that is a separate extension and must
expand to the existing `and-left`/`and-right` tree before checking.

## Standalone measured experiment

`elaborate_even_odd.py` is an isolated Python prototype. It parses the input
into S-expression trees (without evaluating proof constructors), finds repeated
structural subtrees, and constructs a static top-level dictionary. A candidate
entry is retained only when serializing the complete dictionary plus expanded
uses actually reduces byte count. The decoder rejects malformed, duplicate,
unbound, or cyclic names and expands by tree substitution.

Run from this directory:

```sh
python3 elaborate_even_odd.py
```

Measured on the checked-in `svbench_even_odd.sexp`:

| Representation | Bytes | Lines |
| --- | ---: | ---: |
| Original formatted certificate | 34,183 | 674 |
| Original minified with the same renderer | 13,137 | 1 |
| Compact static-dictionary certificate | 3,453 | 1 |

The standalone program reports **exact structural AST equality** after
expansion. The compact file has 31 static definitions and is deliberately
minified. Sharing reduces size by 73.7% relative to the minified original;
the one-line result is a transport/code-size measurement, not a claim
of improved hand-editability or a formatted surface. The prototype and
generated output are not wired into certificate acceptance. The reduction is
source representation only: the same proof AST is restored before the existing
checker, and no proof fact or judgment is trusted by name.
