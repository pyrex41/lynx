\\ Parse the finite derivation constructors shared with seqgen.check.
\\ The reader has already built an inert AST. Lists in the YACC input are
\\ matched structurally, so constructor arity is part of the grammar.

(defcc <sequent-proof>
  [hyp] := hyp;
  [there <sequent-proof>] := [there <sequent-proof>];
  [intro <sequent-proof>] := [intro <sequent-proof>];
  [both <sequent-proof> <sequent-right>] :=
    [both <sequent-proof> <sequent-right>];)

(defcc <sequent-right>
  <sequent-proof> := <sequent-proof>;)

(define parse-sequent-proof
  Ast -> (compile (fn <sequent-proof>) [Ast]))

(define parse-sequent-source
  Text -> (sequent-proof-form (read-from-string-unprocessed Text)))

(define sequent-proof-form
  [Ast] -> (parse-sequent-proof Ast)
  _ -> (simple-error "expected exactly one sequent proof"))
