\\ Host: shen eval -l Shen/evaluation/sequent/smoke.shen
(load "Shen/evaluation/sequent/judgments.shen")
(include [seq.judgments])

(define seq.test
  Certificate Goal Expected ->
    (let Actual (seq.check Certificate Goal)
      (if (= Actual Expected)
          true
          (error "sequent smoke: ~S as ~S: expected ~S, got ~S"
                 Certificate Goal Expected Actual))))

(seq.test [intro hyp] [implies 1 1] true)
(seq.test hyp 1 false)
(seq.test [intro [intro [there hyp]]] [implies 1 [implies 2 1]] true)
(seq.test [intro [intro hyp]] [implies 1 [implies 2 2]] true)
(seq.test [intro [intro hyp]] [implies 1 [implies 2 1]] false)
(seq.test [intro hyp] [implies [implies 1 2] [implies 1 2]] true)
(seq.test [intro [both hyp hyp]] [implies 1 [and 1 1]] true)
(seq.test [intro [left 2 hyp]] [implies [and 1 2] 1] true)
(seq.test [intro [right 1 hyp]] [implies [and 1 2] 2] true)
(seq.test [intro [intro [seq.mp 1 [there hyp] hyp]]]
          [implies [implies 1 2] [implies 1 2]] true)
\\ An introduced assumption cannot escape into the other conjunction branch.
(seq.test [both [intro hyp] hyp] [and [implies 1 1] 1] false)
\\ Nor can an implication proof's antecedent escape into its sibling premise.
(seq.test [seq.mp 1 [intro hyp] hyp] 1 false)
(seq.test [intro [there hyp]] [implies 1 1] false)
(seq.test [intro hyp] [implies 1 2] false)
\\ No symbolic atoms, variables, malformed certificates, or executable calls.
(seq.test [intro hyp] [implies p p] false)
(seq.test [intro hyp] [implies X X] false)
(seq.test [error "not executed"] 1 false)
(seq.test [left [error "not executed"] hyp] 1 false)
(seq.test [intro hyp extra] [implies 1 1] false)
(output "sequent propositional smoke passed~%")
