\\ No original evaluator is loaded here: mismatched seals must short-circuit.
(define sb.expect
  X X -> true
  _ _ -> (simple-error "parity bridge adversarial check failed"))

(sb.expect true (sb.check [] [] [] [] [] [implies a a] [intro [hypothesis]]))
(sb.expect false (sb.check [] [] [] [] [] [implies a b] [intro [hypothesis]]))
(sb.expect true (sb.check [] [] [] [b a] [] [and a b]
  [and-intro [hypothesis] [hypothesis]]))
(sb.expect false (sb.check [] [] [] [b] [] [and a b]
  [and-intro [hypothesis] [hypothesis]]))
(sb.expect false (= (sb.formula [and a b]) (sb.formula [opaque [and a b]])))
(sb.expect false (seqgen.check [] [] [] []
  (sb.context [a]) (sb.formula a) [sealed [b] a [hypothesis]]))
(sb.expect false (seqgen.check [] [] [] []
  (sb.context [a]) (sb.formula b) [sealed [a] a [hypothesis]]))
(output "parity bridge adversarial cases passed~%")
