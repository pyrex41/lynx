\* Load after generated rules. An error is raised for any mismatch. *\
(define seqgen.expect
  Expected Actual -> (if (= Expected Actual) true (simple-error "sequent mismatch")))

(seqgen.expect true (seqgen.check [1] 1 hyp))
(seqgen.expect false (seqgen.check [] 1 hyp))
(seqgen.expect false (seqgen.check [2 1] 1 hyp))
(seqgen.expect true (seqgen.check [2 1] 1 [there hyp]))
(seqgen.expect false (seqgen.check [] 1 [there hyp]))
(seqgen.expect true (seqgen.check [] [implies 1 1] [intro hyp]))
(seqgen.expect false (seqgen.check [] [implies 1 2] [intro hyp]))
(seqgen.expect true (seqgen.check [1 2] [and 1 2] [both hyp [there hyp]]))
(seqgen.expect false (seqgen.check [1] [and 1 2] [both hyp hyp]))
(seqgen.expect false (seqgen.check [1] 1 [intro hyp]))
(seqgen.expect false (seqgen.check [1] 1 [hyp extra]))
(seqgen.expect false (seqgen.check [[bogus 1]] [bogus 1] hyp))
(seqgen.expect false (seqgen.check [1 | bogus] 1 hyp))
(output "sequent compiler cases passed~%")
