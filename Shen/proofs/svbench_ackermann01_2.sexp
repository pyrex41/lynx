(cases-integer "m"
  (cases-integer-bound "m" "0"
    (vacuous)
    (cases-integer "n"
      (cases-integer-bound "n" "0"
        (vacuous)
        (returns
      (with-aux
        (forall-nonnegative-integer "a"
          (forall-nonnegative-integer "b"
            (exists-nonnegative-integer "r"
              (returns "Elixir.SVBench.AckermannTest" "ackermann"
                ((ev-var "a") (ev-var "b")) (ev-var "r")))))
        (induct-nonnegative-integer "p"
          (forall-nonnegative-integer-intro "q"
            (exists-nonnegative-integer-intro (ev-add (ev-var "q") (ev-int "1"))
              (normalize-return (evaluate-known))))
          (induct-nonnegative-integer-strong "q"
            (exists-nonnegative-integer-elim
              (exists-nonnegative-integer "r"
                (returns "Elixir.SVBench.AckermannTest" "ackermann"
                  ((ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")) (ev-var "r"))) "u"
              (forall-elim-many
                (forall-nonnegative-integer "b"
                  (exists-nonnegative-integer "r"
                    (returns "Elixir.SVBench.AckermannTest" "ackermann"
                      ((ev-add (ev-var "p") (ev-int "-1")) (ev-var "b")) (ev-var "r"))))
                ((ev-int "1"))
                (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1"))))
              (exists-nonnegative-integer-intro (ev-var "u")
                (with-fact
                  (returns "Elixir.SVBench.AckermannTest" "ackermann"
                    ((ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")) (ev-var "u"))
                  (hypothesis)
                  (evaluate-integer-normalized))))
            (exists-nonnegative-integer-elim
              (exists-nonnegative-integer "r"
                (returns "Elixir.SVBench.AckermannTest" "ackermann"
                  ((ev-var "p") (ev-add (ev-var "q") (ev-int "-1"))) (ev-var "r"))) "u"
              (use-strong-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))
              (exists-nonnegative-integer-elim
                (exists-nonnegative-integer "r"
                  (returns "Elixir.SVBench.AckermannTest" "ackermann"
                    ((ev-add (ev-var "p") (ev-int "-1")) (ev-var "u")) (ev-var "r"))) "v"
                (forall-elim-many
                  (forall-nonnegative-integer "b"
                    (exists-nonnegative-integer "r"
                      (returns "Elixir.SVBench.AckermannTest" "ackermann"
                        ((ev-add (ev-var "p") (ev-int "-1")) (ev-var "b")) (ev-var "r"))))
                  ((ev-var "u"))
                  (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1"))))
                (exists-nonnegative-integer-intro (ev-var "v")
                  (with-fact
                    (returns "Elixir.SVBench.AckermannTest" "ackermann"
                      ((ev-var "p") (ev-add (ev-var "q") (ev-int "-1"))) (ev-var "u"))
                    (hypothesis)
                    (with-fact
                      (returns "Elixir.SVBench.AckermannTest" "ackermann"
                        ((ev-add (ev-var "p") (ev-int "-1")) (ev-var "u")) (ev-var "v"))
                      (hypothesis)
                      (evaluate-integer-normalized))))))))
        (intro
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "r"
              (returns "Elixir.SVBench.AckermannTest" "ackermann"
                ((ev-var "m") (ev-var "n")) (ev-var "r"))) "v"
            (forall-elim-many
              (forall-nonnegative-integer "a"
                (forall-nonnegative-integer "b"
                  (exists-nonnegative-integer "r"
                    (returns "Elixir.SVBench.AckermannTest" "ackermann"
                      ((ev-var "a") (ev-var "b")) (ev-var "r")))))
              ((ev-var "m") (ev-var "n"))
              (hypothesis))
            (evaluate-with
              (returns "Elixir.SVBench.AckermannTest" "ackermann"
                ((ev-var "m") (ev-var "n")) (ev-var "v"))
              (hypothesis))))))
      )
    (vacuous)))
  (vacuous))
