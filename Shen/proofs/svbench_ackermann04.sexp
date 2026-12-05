(cases-integer
  "m"
  (cases-integer-bound
    "m"
    "0"
    (vacuous)
    (cases-integer
      "n"
      (cases-integer-bound
        "n"
        "0"
        (vacuous)
        (cases-integer-bound
          "m"
          "2"
          (returns (intro (evaluate-known)))
          (returns
            (with-aux
              (forall-nonnegative-integer
                "a"
                (returns
                  "Elixir.SVBench.AckermannTest"
                  "ackermann"
                  ((ev-int "1") (ev-var "a"))
                  (ev-add (ev-var "a") (ev-int "2"))))
              (induct-nonnegative-integer
                "p"
                (normalize-return (evaluate-known))
                (with-fact
                  (returns
                    "Elixir.SVBench.AckermannTest"
                    "ackermann"
                    ((ev-int "1") (ev-add (ev-var "p") (ev-int "-1")))
                    (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2")))
                  (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
                  (evaluate-integer-normalized)))
              (with-scoped-aux
                (forall-nonnegative-integer
                  "a"
                  (returns
                    "Elixir.SVBench.AckermannTest"
                    "ackermann"
                    ((ev-int "2") (ev-var "a"))
                    (ev-add (ev-mul (ev-int "2") (ev-var "a")) (ev-int "3"))))
                (induct-nonnegative-integer
                  "q"
                  (normalize-return (evaluate-known))
                  (with-fact
                    (returns
                      "Elixir.SVBench.AckermannTest"
                      "ackermann"
                      ((ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                      (ev-add
                        (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                        (ev-int "3")))
                    (use-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))
                    (with-fact
                      (returns
                        "Elixir.SVBench.AckermannTest"
                        "ackermann"
                        ((ev-int "1")
                          (ev-add
                            (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                            (ev-int "3")))
                        (ev-add
                          (ev-add
                            (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                            (ev-int "3"))
                          (ev-int "2")))
                      (forall-elim-many
                        (forall-nonnegative-integer
                          "a"
                          (returns
                            "Elixir.SVBench.AckermannTest"
                            "ackermann"
                            ((ev-int "1") (ev-var "a"))
                            (ev-add (ev-var "a") (ev-int "2"))))
                        ((ev-add
                           (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                           (ev-int "3")))
                        (hypothesis))
                      (with-scoped-aux
                        (returns
                          "Elixir.SVBench.AckermannTest"
                          "ackermann"
                          ((ev-int "2") (ev-var "q"))
                          (ev-add
                            (ev-add
                              (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                              (ev-int "3"))
                            (ev-int "2")))
                        (normalize-return (evaluate-known))
                        (normalize-return (hypothesis))))))
                (with-scoped-aux
                  (forall-nonnegative-integer
                    "a"
                    (forall-nonnegative-integer
                      "b"
                      (exists-nonnegative-integer
                        "d"
                        (returns
                          "Elixir.SVBench.AckermannTest"
                          "ackermann"
                          ((ev-add (ev-var "a") (ev-int "2")) (ev-var "b"))
                          (ev-add
                            (ev-add (ev-mul (ev-int "2") (ev-var "b")) (ev-int "3"))
                            (ev-var "d"))))))
                  (induct-nonnegative-integer
                    "p"
                    (forall-nonnegative-integer-intro
                      "x"
                      (exists-nonnegative-integer-intro
                        (ev-int "0")
                        (with-scoped-aux
                          (returns
                            "Elixir.SVBench.AckermannTest"
                            "ackermann"
                            ((ev-int "2") (ev-var "x"))
                            (ev-add (ev-mul (ev-int "2") (ev-var "x")) (ev-int "3")))
                          (forall-elim-many
                            (forall-nonnegative-integer
                              "a"
                              (returns
                                "Elixir.SVBench.AckermannTest"
                                "ackermann"
                                ((ev-int "2") (ev-var "a"))
                                (ev-add (ev-mul (ev-int "2") (ev-var "a")) (ev-int "3"))))
                            ((ev-var "x"))
                            (hypothesis))
                          (normalize-return (hypothesis)))))
                    (induct-nonnegative-integer-strong
                      "q"
                      (exists-nonnegative-integer-elim
                        (exists-nonnegative-integer
                          "d"
                          (returns
                            "Elixir.SVBench.AckermannTest"
                            "ackermann"
                            ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2")) (ev-int "1"))
                            (ev-add
                              (ev-add (ev-mul (ev-int "2") (ev-int "1")) (ev-int "3"))
                              (ev-var "d"))))
                        "u"
                        (forall-elim-many
                          (forall-nonnegative-integer
                            "b"
                            (exists-nonnegative-integer
                              "d"
                              (returns
                                "Elixir.SVBench.AckermannTest"
                                "ackermann"
                                ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2"))
                                  (ev-var "b"))
                                (ev-add
                                  (ev-add (ev-mul (ev-int "2") (ev-var "b")) (ev-int "3"))
                                  (ev-var "d")))))
                          ((ev-int "1"))
                          (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1"))))
                        (exists-nonnegative-integer-intro
                          (ev-add (ev-var "u") (ev-int "2"))
                          (with-fact
                            (returns
                              "Elixir.SVBench.AckermannTest"
                              "ackermann"
                              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2"))
                                (ev-int "1"))
                              (ev-add
                                (ev-add (ev-mul (ev-int "2") (ev-int "1")) (ev-int "3"))
                                (ev-var "u")))
                            (hypothesis)
                            (with-scoped-aux
                              (returns
                                "Elixir.SVBench.AckermannTest"
                                "ackermann"
                                ((ev-add (ev-var "p") (ev-int "2")) (ev-int "0"))
                                (ev-add (ev-var "u") (ev-int "5")))
                              (evaluate-known)
                              (normalize-return (hypothesis))))))
                      (exists-nonnegative-integer-elim
                        (exists-nonnegative-integer
                          "d"
                          (returns
                            "Elixir.SVBench.AckermannTest"
                            "ackermann"
                            ((ev-add (ev-var "p") (ev-int "2")) (ev-add (ev-var "q") (ev-int "-1")))
                            (ev-add
                              (ev-add
                                (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                (ev-int "3"))
                              (ev-var "d"))))
                        "u"
                        (use-strong-induction-hypothesis (ev-add (ev-var "q") (ev-int "-1")))
                        (exists-nonnegative-integer-elim
                          (exists-nonnegative-integer
                            "d"
                            (returns
                              "Elixir.SVBench.AckermannTest"
                              "ackermann"
                              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2"))
                                (ev-add
                                  (ev-add
                                    (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                    (ev-int "3"))
                                  (ev-var "u")))
                              (ev-add
                                (ev-add
                                  (ev-mul
                                    (ev-int "2")
                                    (ev-add
                                      (ev-add
                                        (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                        (ev-int "3"))
                                      (ev-var "u")))
                                  (ev-int "3"))
                                (ev-var "d"))))
                          "v"
                          (forall-elim-many
                            (forall-nonnegative-integer
                              "b"
                              (exists-nonnegative-integer
                                "d"
                                (returns
                                  "Elixir.SVBench.AckermannTest"
                                  "ackermann"
                                  ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2"))
                                    (ev-var "b"))
                                  (ev-add
                                    (ev-add (ev-mul (ev-int "2") (ev-var "b")) (ev-int "3"))
                                    (ev-var "d")))))
                            ((ev-add
                               (ev-add
                                 (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                 (ev-int "3"))
                               (ev-var "u")))
                            (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1"))))
                          (exists-nonnegative-integer-intro
                            (ev-add
                              (ev-var "u")
                              (ev-add
                                (ev-mul (ev-int "2") (ev-var "q"))
                                (ev-add (ev-var "u") (ev-add (ev-var "v") (ev-int "2")))))
                            (with-fact
                              (returns
                                "Elixir.SVBench.AckermannTest"
                                "ackermann"
                                ((ev-add (ev-var "p") (ev-int "2"))
                                  (ev-add (ev-var "q") (ev-int "-1")))
                                (ev-add
                                  (ev-add
                                    (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                    (ev-int "3"))
                                  (ev-var "u")))
                              (hypothesis)
                              (with-fact
                                (returns
                                  "Elixir.SVBench.AckermannTest"
                                  "ackermann"
                                  ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "2"))
                                    (ev-add
                                      (ev-add
                                        (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                        (ev-int "3"))
                                      (ev-var "u")))
                                  (ev-add
                                    (ev-add
                                      (ev-mul
                                        (ev-int "2")
                                        (ev-add
                                          (ev-add
                                            (ev-mul
                                              (ev-int "2")
                                              (ev-add (ev-var "q") (ev-int "-1")))
                                            (ev-int "3"))
                                          (ev-var "u")))
                                      (ev-int "3"))
                                    (ev-var "v")))
                                (hypothesis)
                                (with-fact
                                  (returns
                                    "Elixir.SVBench.AckermannTest"
                                    "ackermann"
                                    ((ev-add (ev-var "p") (ev-int "1"))
                                      (ev-add
                                        (ev-add
                                          (ev-mul (ev-int "2") (ev-add (ev-var "q") (ev-int "-1")))
                                          (ev-int "3"))
                                        (ev-var "u")))
                                    (ev-add
                                      (ev-add
                                        (ev-mul
                                          (ev-int "2")
                                          (ev-add
                                            (ev-add
                                              (ev-mul
                                                (ev-int "2")
                                                (ev-add (ev-var "q") (ev-int "-1")))
                                              (ev-int "3"))
                                            (ev-var "u")))
                                        (ev-int "3"))
                                      (ev-var "v")))
                                  (normalize-return (hypothesis))
                                  (with-scoped-aux
                                    (returns
                                      "Elixir.SVBench.AckermannTest"
                                      "ackermann"
                                      ((ev-add (ev-var "p") (ev-int "2")) (ev-var "q"))
                                      (ev-add
                                        (ev-add
                                          (ev-mul
                                            (ev-int "2")
                                            (ev-add
                                              (ev-add
                                                (ev-mul
                                                  (ev-int "2")
                                                  (ev-add (ev-var "q") (ev-int "-1")))
                                                (ev-int "3"))
                                              (ev-var "u")))
                                          (ev-int "3"))
                                        (ev-var "v")))
                                    (normalize-return (evaluate-known))
                                    (normalize-return (normalize-return (hypothesis))))))))))))
                  (intro
                    (exists-nonnegative-integer-elim
                      (exists-nonnegative-integer
                        "d"
                        (returns
                          "Elixir.SVBench.AckermannTest"
                          "ackermann"
                          ((ev-add (ev-add (ev-var "m") (ev-int "-2")) (ev-int "2")) (ev-var "n"))
                          (ev-add
                            (ev-add (ev-mul (ev-int "2") (ev-var "n")) (ev-int "3"))
                            (ev-var "d"))))
                      "s"
                      (forall-elim-many
                        (forall-nonnegative-integer
                          "a"
                          (forall-nonnegative-integer
                            "b"
                            (exists-nonnegative-integer
                              "d"
                              (returns
                                "Elixir.SVBench.AckermannTest"
                                "ackermann"
                                ((ev-add (ev-var "a") (ev-int "2")) (ev-var "b"))
                                (ev-add
                                  (ev-add (ev-mul (ev-int "2") (ev-var "b")) (ev-int "3"))
                                  (ev-var "d"))))))
                        ((ev-add (ev-var "m") (ev-int "-2")) (ev-var "n"))
                        (hypothesis))
                      (with-scoped-aux
                        (returns
                          "Elixir.SVBench.AckermannTest"
                          "ackermann"
                          ((ev-var "m") (ev-var "n"))
                          (ev-add
                            (ev-add (ev-var "n") (ev-add (ev-var "n") (ev-int "3")))
                            (ev-var "s")))
                        (normalize-return (hypothesis))
                        (evaluate-with
                          (returns
                            "Elixir.SVBench.AckermannTest"
                            "ackermann"
                            ((ev-var "m") (ev-var "n"))
                            (ev-add
                              (ev-add (ev-var "n") (ev-add (ev-var "n") (ev-int "3")))
                              (ev-var "s")))
                          (hypothesis)))))))))))
      (vacuous)))
  (vacuous))
