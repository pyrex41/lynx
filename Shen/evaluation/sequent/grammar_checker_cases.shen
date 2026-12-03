\\ Exercise the same text-to-derivation route on the host and native builds.
(define seqdemo.check
  Goal Text ->
    (trap-error (seqgen.check [] Goal (parse-sequent-source Text))
                (/. Error false)))

(define seqdemo.main
  -> (if (and (seqdemo.check [implies 1 [implies 2 [and 1 2]]]
                 "(intro (intro (both (there (hyp)) (hyp))))")
          (and (not (seqdemo.check [implies 1 [implies 2 [and 2 2]]]
                      "(intro (intro (both (there (hyp)) (hyp))))"))
            (and (not (seqdemo.check [implies 1 1] "(intro (hyp)) (hyp)"))
                 (not (seqdemo.check [implies 1 1] "(set seqdemo.bad true)")))))
       (output "sequent grammar and checker cases passed~%")
       (simple-error "sequent grammar and checker case failed")))

(seqdemo.main)
