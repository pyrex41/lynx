(returns
  (with-aux
    (forall "input"
      (implies
        (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "input")) (ev-atom "true"))
        (forall "accumulator"
          (implies
            (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "accumulator")) (ev-atom "true"))
            (exists "output"
              (and
                (returns "Elixir.ReverseProofsTest" "reverse"
                  ((ev-var "input") (ev-var "accumulator"))
                  (ev-var "output"))
                (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "output")) (ev-atom "true"))))))))
    (induct-list "head" "tail"
      (intro
        (forall-intro "current_accumulator"
          (intro (exists-intro (ev-var "current_accumulator") (and-intro (evaluate-known) (hypothesis))))))
      (intro
        (forall-intro "current_accumulator"
          (intro
            (exists-elim
              (exists "output"
                (and
                  (returns "Elixir.ReverseProofsTest" "reverse"
                    ((ev-var "tail") (ev-cons (ev-var "head") (ev-var "current_accumulator")))
                    (ev-var "output"))
                  (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "output")) (ev-atom "true"))))
              "obtained"
              (apply
                (returns "Elixir.ReverseProofsTest" "proper_list"
                  ((ev-cons (ev-var "head") (ev-var "current_accumulator")))
                  (ev-atom "true"))
                (forall-elim
                  (forall "accumulator"
                    (implies
                      (returns "Elixir.ReverseProofsTest" "proper_list"
                        ((ev-var "accumulator"))
                        (ev-atom "true"))
                      (exists "output"
                        (and
                          (returns "Elixir.ReverseProofsTest" "reverse"
                            ((ev-var "tail") (ev-var "accumulator"))
                            (ev-var "output"))
                          (returns "Elixir.ReverseProofsTest" "proper_list"
                            ((ev-var "output"))
                            (ev-atom "true"))))))
                  (ev-cons (ev-var "head") (ev-var "current_accumulator"))
                  (apply
                    (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "tail")) (ev-atom "true"))
                    (hypothesis)
                    (list-predicate-tail)))
                (with-fact
                  (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "current_accumulator")) (ev-atom "true"))
                  (hypothesis)
                  (evaluate-known)))
              (exists-intro
                (ev-var "obtained")
                (and-intro
                  (with-fact
                    (returns "Elixir.ReverseProofsTest" "reverse"
                      ((ev-var "tail") (ev-cons (ev-var "head") (ev-var "current_accumulator")))
                      (ev-var "obtained"))
                    (and-left
                      (returns "Elixir.ReverseProofsTest" "proper_list"
                        ((ev-var "obtained"))
                        (ev-atom "true"))
                      (hypothesis))
                    (evaluate-known))
                  (and-right
                    (returns "Elixir.ReverseProofsTest" "reverse"
                      ((ev-var "tail") (ev-cons (ev-var "head") (ev-var "current_accumulator")))
                      (ev-var "obtained"))
                    (hypothesis))))))))
      (vacuous))
    (intro
      (exists-elim
        (exists "output"
          (and
            (returns "Elixir.ReverseProofsTest" "reverse"
              ((ev-var "list") (ev-var "acc"))
              (ev-var "output"))
            (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "output")) (ev-atom "true"))))
        "result"
        (apply
          (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "acc")) (ev-atom "true"))
          (forall-elim
            (forall "accumulator"
              (implies
                (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "accumulator")) (ev-atom "true"))
                (exists "output"
                  (and
                    (returns "Elixir.ReverseProofsTest" "reverse"
                      ((ev-var "list") (ev-var "accumulator"))
                      (ev-var "output"))
                    (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "output")) (ev-atom "true"))))))
            (ev-var "acc")
            (apply
              (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "list")) (ev-atom "true"))
              (forall-elim
                (forall "input"
                  (implies
                    (returns "Elixir.ReverseProofsTest" "proper_list"
                      ((ev-var "input"))
                      (ev-atom "true"))
                    (forall "accumulator"
                      (implies
                        (returns "Elixir.ReverseProofsTest" "proper_list"
                          ((ev-var "accumulator"))
                          (ev-atom "true"))
                        (exists "output"
                          (and
                            (returns "Elixir.ReverseProofsTest" "reverse"
                              ((ev-var "input") (ev-var "accumulator"))
                              (ev-var "output"))
                            (returns "Elixir.ReverseProofsTest" "proper_list"
                              ((ev-var "output"))
                              (ev-atom "true"))))))))
                (ev-var "list")
                (hypothesis))
              (andalso-part "left"
                (returns "Elixir.ReverseProofsTest" "reverse_list:requires"
                  ((ev-var "list") (ev-var "acc"))
                  (ev-atom "true"))
                (hypothesis))))
          (andalso-part "right"
            (returns "Elixir.ReverseProofsTest" "reverse_list:requires"
              ((ev-var "list") (ev-var "acc"))
              (ev-atom "true"))
            (hypothesis)))
        (with-fact
          (returns "Elixir.ReverseProofsTest" "reverse"
            ((ev-var "list") (ev-var "acc"))
            (ev-var "result"))
          (and-left
            (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "result")) (ev-atom "true"))
            (hypothesis))
          (evaluate-with
            (returns "Elixir.ReverseProofsTest" "proper_list" ((ev-var "result")) (ev-atom "true"))
            (and-right
              (returns "Elixir.ReverseProofsTest" "reverse"
                ((ev-var "list") (ev-var "acc"))
                (ev-var "result"))
              (hypothesis))))))))
