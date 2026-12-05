(cases-integer "n"
  (cases-integer-bound "n" "0"
    (vacuous)
    (returns
      (with-aux
        (forall-nonnegative-integer "a"
          (returns "Elixir.SVBench.AckermannTest" "ackermann"
            ((ev-int "1") (ev-var "a"))
            (ev-add (ev-var "a") (ev-int "2"))))
        (induct-nonnegative-integer "p"
          (normalize-return (evaluate-known))
          (with-fact
            (returns "Elixir.SVBench.AckermannTest" "ackermann"
              ((ev-int "1") (ev-add (ev-var "p") (ev-int "-1")))
              (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2")))
            (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
            (evaluate-integer-normalized)))
        (with-scoped-aux
          (forall-nonnegative-integer "a"
            (returns "Elixir.SVBench.AckermannTest" "ackermann"
              ((ev-int "2") (ev-var "a"))
              (ev-add (ev-mul (ev-int "2") (ev-var "a")) (ev-int "3"))))
          (induct-nonnegative-integer "q"
            (normalize-return (evaluate-known))
            (with-fact
              (returns "Elixir.SVBench.AckermannTest" "ackermann"
                ((ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                (ev-add (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1"))) (ev-int "3")))
              (use-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))
              (with-fact
                (returns "Elixir.SVBench.AckermannTest" "ackermann"
                  ((ev-int "1")
                    (ev-add (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1"))) (ev-int "3")))
                  (ev-add
                    (ev-add (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1"))) (ev-int "3"))
                    (ev-int "2")))
                (forall-elim-many
                  (forall-nonnegative-integer "a"
                    (returns "Elixir.SVBench.AckermannTest" "ackermann"
                      ((ev-int "1") (ev-var "a"))
                      (ev-add (ev-var "a") (ev-int "2"))))
                  ((ev-add (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1"))) (ev-int "3")))
                  (hypothesis))
                (with-scoped-aux
                  (returns "Elixir.SVBench.AckermannTest" "ackermann"
                    ((ev-int "2") (ev-var "q"))
                    (ev-add
                      (ev-add (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1"))) (ev-int "3"))
                      (ev-int "2")))
                  (normalize-return (evaluate-known))
                  (normalize-return (hypothesis))))))
          (intro
            (with-scoped-aux
              (returns "Elixir.SVBench.AckermannTest" "ackermann"
                ((ev-int "2") (ev-var "n"))
                (ev-add (ev-mul (ev-int "2") (ev-var "n")) (ev-int "3")))
              (forall-elim-many
                (forall-nonnegative-integer "a"
                  (returns "Elixir.SVBench.AckermannTest" "ackermann"
                    ((ev-int "2") (ev-var "a"))
                    (ev-add (ev-mul (ev-int "2") (ev-var "a")) (ev-int "3"))))
                ((ev-var "n")) (hypothesis))
              (evaluate-with
                (returns "Elixir.SVBench.AckermannTest" "ackermann"
                  ((ev-int "2") (ev-var "n"))
                  (ev-add (ev-var "n") (ev-add (ev-var "n") (ev-int "3"))))
                (normalize-return (hypothesis)))))))))
  (vacuous))
