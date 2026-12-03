\\ Parse only the finite derivation constructors in seq.judgments.
\\ The reader has already built an inert AST. Lists in the YACC input are
\\ matched structurally, so constructor arity is part of the grammar.

(defcc <sequent-proof>
  [hyp] := [hyp];
  [intro <sequent-proof>] := [intro <sequent-proof>];
  [both <sequent-proof> <sequent-proof>] :=
    [both <sequent-proof> <sequent-proof>];)

(define parse-sequent-proof
  Ast -> (do (compile (fn <sequent-proof>) [Ast]) Ast))
