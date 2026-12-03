\\ A deliberately small surface syntax for scoped return proofs.
\\ The grammar produces inert data only; proof checking remains elsewhere.

(defcc <sequent-proof>
  hypothesis Name Type <sequent-proof> := [[hypothesis Name Type] | <sequent-proof>];
  evaluate Expression <sequent-proof> := [[evaluate Expression] | <sequent-proof>];
  intro Name <sequent-proof> := [[intro Name] | <sequent-proof>];
  and-intro <sequent-proof> := [[and-intro] | <sequent-proof>];
  case-split Name <sequent-proof> := [[case-split Name] | <sequent-proof>];
  <e> := [];)

(define parse-sequent-proof
  Tokens -> (compile (fn <sequent-proof>) Tokens))
