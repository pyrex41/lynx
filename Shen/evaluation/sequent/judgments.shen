\\ Experimental propositional fragment. In a fresh trusted Shen image, load
\\ this file and (include [seq.judgments]) before calling seq.check.
\\ Do not expose shen.typecheck itself as a certificate API: it also consults
\\ built-in and ambient datatype rules. Do not allow untrusted datatype
\\ definitions, function redefinitions, or changes to the included rules.
\\ Formulae and certificates below are data, never evaluated as expressions.
\\
\\ Scope invariant for these rules: each hyp leaf selects an entry of the
\\ context at that leaf; an intro adds its antecedent only in its one premise.
\\ Proof by induction on a derivation: hyp selects the head; there selects from
\\ the tail by induction; intro discharges its new head; both, left, right and
\\ seq.mp pass their unchanged context to each premise. Thus assumptions from
\\ one premise cannot be used by another or escape an intro. This permits
\\ ordinary weakening via there; it does not assert that adding a hypothesis
\\ to an explicitly supplied context would be forbidden. seq.check starts
\\ with the empty context. This argument is about the displayed rules, not a
\\ machine-checked proof of Shen's type checker or its ambient rule set.
(datatype seq.judgments
  ____________________________________
  hyp : (seq.proves [Goal | Context] Goal);

  Proof : (seq.proves Context Goal);
  ________________________________________________
  (there Proof) : (seq.proves [Ignored | Context] Goal);

  Proof : (seq.proves [A | Context] B);
  __________________________________________
  (intro Proof) : (seq.proves Context (implies A B));

  P : (seq.proves Context A);
  Q : (seq.proves Context B);
  _____________________________________________
  (both P Q) : (seq.proves Context (and A B));

  P : (seq.proves Context (and A B));
  ____________________________________
  (left B P) : (seq.proves Context A);

  P : (seq.proves Context (and A B));
  ____________________________________
  (right A P) : (seq.proves Context B);

  P : (seq.proves Context (implies A B));
  Q : (seq.proves Context A);
  _______________________________________
  (seq.mp A P Q) : (seq.proves Context B);)

\\ The only atomic propositions are ground integers. This excludes type
\\ variables, executable terms and arbitrary symbolic type constructors.
(define seq.formula?
  [implies A B] -> (and (seq.formula? A) (seq.formula? B))
  [and A B] -> (and (seq.formula? A) (seq.formula? B))
  N -> (integer? N))

\\ Annotations on eliminators are themselves ground formulae.
(define seq.certificate?
  hyp -> true
  [there P] -> (seq.certificate? P)
  [intro P] -> (seq.certificate? P)
  [both P Q] -> (and (seq.certificate? P) (seq.certificate? Q))
  [left B P] -> (and (seq.formula? B) (seq.certificate? P))
  [right A P] -> (and (seq.formula? A) (seq.certificate? P))
  [seq.mp A P Q] -> (and (seq.formula? A)
                          (seq.certificate? P)
                          (seq.certificate? Q))
  _ -> false)

\\ Only closed judgments are exposed: premises enter scope exclusively under
\\ intro. A success from shen.typecheck is the type, not the boolean true.
(define seq.check
  Certificate Goal ->
    (and (seq.formula? Goal)
         (seq.certificate? Certificate)
         (= (shen.typecheck Certificate [seq.proves [] Goal])
            [seq.proves [] Goal])))
