\* Load after generated rules.  An error is raised for any mismatch. *\
(define seq.expect
  Expected Actual -> (if (= Expected Actual) true (simple-error "sequent mismatch")))

(seq.expect true (seq.check [[atom p]] [atom p] [assume]))
(seq.expect false (seq.check [] [atom p] [assume]))
(seq.expect true (seq.check [] [imp [atom p] [atom p]] [imp-intro [assume]]))
(seq.expect false (seq.check [] [imp [atom p] [atom q]] [imp-intro [assume]]))
(seq.expect true (seq.check [[atom p] [atom q]] [and [atom p] [atom q]] [and-intro [assume] [assume]]))
(seq.expect false (seq.check [[atom p]] [and [atom p] [atom q]] [and-intro [assume] [assume]]))
(seq.expect false (seq.check [[atom p]] [atom p] [imp-intro [assume]]))
(seq.expect false (seq.check [[atom p]] [atom p] [assume extra]))
(seq.expect false (seq.check [[bogus p]] [bogus p] [assume]))
(seq.expect false (seq.check [atom p] [atom p] [assume]))
(output "sequent compiler cases passed~%")
