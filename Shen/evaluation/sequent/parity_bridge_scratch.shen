\\ Experimental injective embedding: preserve all nonlogical formulas verbatim.
(define sb.formula
  [implies A B] -> [implies (sb.formula A) (sb.formula B)]
  [and A B] -> [and (sb.formula A) (sb.formula B)]
  A -> [opaque A])

(define sb.context
  [] -> []
  [A | Rest] -> [(sb.formula A) | (sb.context Rest)])

\\ Hypothesis uses the exact original context and the generated positional rule.
(define sb.find
  Goal [] -> missing
  Goal [Goal | _] -> hyp
  Goal [_ | Rest] -> [there (sb.find Goal Rest)])

\\ Unsupported syntax is a checked leaf, bound to exact goal and context.
(define sb.proof
  Context [implies A B] [intro P] -> [intro (sb.proof [A | Context] B P)]
  Context [and A B] [and-intro L R] ->
    [both (sb.proof Context A L) (sb.proof Context B R)]
  Context Goal [hypothesis] -> (sb.find Goal Context)
  Context Goal Proof -> [sealed Context Goal Proof])

(define sb.check
  Files Allowed Refinements Context Facts Goal Proof ->
    (seqgen.check Files Allowed Refinements Facts
      (sb.context Context) (sb.formula Goal) (sb.proof Context Goal Proof)))
