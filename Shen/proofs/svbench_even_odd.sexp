(cases-integer
  "n"
  (returns
    (with-aux
      (forall-integer
        "z"
        (implies
          (returns
            "Elixir.SVBench.EvenOddTest"
            "evenodd01_1:requires"
            ((ev-var "z"))
            (ev-atom "true"))
          (returns
            "Elixir.SVBench.EvenOddTest"
            "evenodd01_1:ensures"
            ((ev-var "z"))
            (ev-atom "true"))))
      (forall-integer-intro
        "w"
        (cases-integer-bound
          "w"
          "0"
          (vacuous)
          (cases-integer-parity
            "w"
            (intro
              (with-aux
                (forall-nonnegative-integer
                  "x"
                  (and
                    (implies
                      (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
                      (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "0")))
                    (and
                      (implies
                        (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                        (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "1")))
                      (and
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "1")))
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "0")))))))
                (induct-nonnegative-integer-from-two
                  "k"
                  (and-intro
                    (intro (evaluate))
                    (and-intro (vacuous) (and-intro (intro (evaluate)) (vacuous))))
                  (and-intro
                    (vacuous)
                    (and-intro (intro (evaluate)) (and-intro (vacuous) (intro (evaluate)))))
                  (cases-integer-parity
                    "k"
                    (and-intro
                      (intro
                        (evaluate-with
                          (returns
                            "Elixir.SVBench.EvenOddTest"
                            "even?"
                            ((ev-add (ev-var "k") (ev-int "-1")))
                            (ev-int "0"))
                          (apply
                            (returns
                              "Erlang.erlang"
                              "rem"
                              ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                              (ev-int "1"))
                            (and-right
                              (implies
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "0"))
                                (returns
                                  "Elixir.SVBench.EvenOddTest"
                                  "even?"
                                  ((ev-add (ev-var "k") (ev-int "-1")))
                                  (ev-int "1")))
                              (and-right
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "odd?"
                                    ((ev-add (ev-var "k") (ev-int "-1")))
                                    (ev-int "1")))
                                (and-right
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                      (ev-int "0"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "odd?"
                                      ((ev-add (ev-var "k") (ev-int "-1")))
                                      (ev-int "0")))
                                  (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))))
                            (evaluate))))
                      (and-intro
                        (vacuous)
                        (and-intro
                          (intro
                            (evaluate-with
                              (returns
                                "Elixir.SVBench.EvenOddTest"
                                "odd?"
                                ((ev-add (ev-var "k") (ev-int "-1")))
                                (ev-int "1"))
                              (apply
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "1"))
                                (and-left
                                  (and
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "even?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "1")))
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "1"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "even?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0"))))
                                  (and-right
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0")))
                                    (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1")))))
                                (evaluate))))
                          (vacuous))))
                    (and-intro
                      (vacuous)
                      (and-intro
                        (intro
                          (evaluate-with
                            (returns
                              "Elixir.SVBench.EvenOddTest"
                              "even?"
                              ((ev-add (ev-var "k") (ev-int "-1")))
                              (ev-int "1"))
                            (apply
                              (returns
                                "Erlang.erlang"
                                "rem"
                                ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                (ev-int "0"))
                              (and-left
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "even?"
                                    ((ev-add (ev-var "k") (ev-int "-1")))
                                    (ev-int "0")))
                                (and-right
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                      (ev-int "1"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "odd?"
                                      ((ev-add (ev-var "k") (ev-int "-1")))
                                      (ev-int "1")))
                                  (and-right
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0")))
                                    (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))))
                              (evaluate))))
                        (and-intro
                          (vacuous)
                          (intro
                            (evaluate-with
                              (returns
                                "Elixir.SVBench.EvenOddTest"
                                "odd?"
                                ((ev-add (ev-var "k") (ev-int "-1")))
                                (ev-int "0"))
                              (apply
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "0"))
                                (and-left
                                  (and
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "1"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "1")))
                                    (and
                                      (implies
                                        (returns
                                          "Erlang.erlang"
                                          "rem"
                                          ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                          (ev-int "0"))
                                        (returns
                                          "Elixir.SVBench.EvenOddTest"
                                          "even?"
                                          ((ev-add (ev-var "k") (ev-int "-1")))
                                          (ev-int "1")))
                                      (implies
                                        (returns
                                          "Erlang.erlang"
                                          "rem"
                                          ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                          (ev-int "1"))
                                        (returns
                                          "Elixir.SVBench.EvenOddTest"
                                          "even?"
                                          ((ev-add (ev-var "k") (ev-int "-1")))
                                          (ev-int "0")))))
                                  (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))
                                (evaluate)))))))))
                (evaluate-with
                  (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "w")) (ev-int "0"))
                  (apply
                    (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "0"))
                    (and-left
                      (and
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "1"))
                          (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "w")) (ev-int "1")))
                        (and
                          (implies
                            (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "0"))
                            (returns
                              "Elixir.SVBench.EvenOddTest"
                              "even?"
                              ((ev-var "w"))
                              (ev-int "1")))
                          (implies
                            (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "1"))
                            (returns
                              "Elixir.SVBench.EvenOddTest"
                              "even?"
                              ((ev-var "w"))
                              (ev-int "0")))))
                      (forall-nonnegative-integer-elim
                        (forall-nonnegative-integer
                          "x"
                          (and
                            (implies
                              (returns
                                "Erlang.erlang"
                                "rem"
                                ((ev-var "x") (ev-int "2"))
                                (ev-int "0"))
                              (returns
                                "Elixir.SVBench.EvenOddTest"
                                "odd?"
                                ((ev-var "x"))
                                (ev-int "0")))
                            (and
                              (implies
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-var "x") (ev-int "2"))
                                  (ev-int "1"))
                                (returns
                                  "Elixir.SVBench.EvenOddTest"
                                  "odd?"
                                  ((ev-var "x"))
                                  (ev-int "1")))
                              (and
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-var "x") (ev-int "2"))
                                    (ev-int "0"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "even?"
                                    ((ev-var "x"))
                                    (ev-int "1")))
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-var "x") (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "even?"
                                    ((ev-var "x"))
                                    (ev-int "0")))))))
                        (ev-var "w")
                        (hypothesis)))
                    (evaluate)))))
            (intro
              (with-aux
                (forall-nonnegative-integer
                  "x"
                  (and
                    (implies
                      (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
                      (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "0")))
                    (and
                      (implies
                        (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                        (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "x")) (ev-int "1")))
                      (and
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "0"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "1")))
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "x") (ev-int "2")) (ev-int "1"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "x")) (ev-int "0")))))))
                (induct-nonnegative-integer-from-two
                  "k"
                  (and-intro
                    (intro (evaluate))
                    (and-intro (vacuous) (and-intro (intro (evaluate)) (vacuous))))
                  (and-intro
                    (vacuous)
                    (and-intro (intro (evaluate)) (and-intro (vacuous) (intro (evaluate)))))
                  (cases-integer-parity
                    "k"
                    (and-intro
                      (intro
                        (evaluate-with
                          (returns
                            "Elixir.SVBench.EvenOddTest"
                            "even?"
                            ((ev-add (ev-var "k") (ev-int "-1")))
                            (ev-int "0"))
                          (apply
                            (returns
                              "Erlang.erlang"
                              "rem"
                              ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                              (ev-int "1"))
                            (and-right
                              (implies
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "0"))
                                (returns
                                  "Elixir.SVBench.EvenOddTest"
                                  "even?"
                                  ((ev-add (ev-var "k") (ev-int "-1")))
                                  (ev-int "1")))
                              (and-right
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "odd?"
                                    ((ev-add (ev-var "k") (ev-int "-1")))
                                    (ev-int "1")))
                                (and-right
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                      (ev-int "0"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "odd?"
                                      ((ev-add (ev-var "k") (ev-int "-1")))
                                      (ev-int "0")))
                                  (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))))
                            (evaluate))))
                      (and-intro
                        (vacuous)
                        (and-intro
                          (intro
                            (evaluate-with
                              (returns
                                "Elixir.SVBench.EvenOddTest"
                                "odd?"
                                ((ev-add (ev-var "k") (ev-int "-1")))
                                (ev-int "1"))
                              (apply
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "1"))
                                (and-left
                                  (and
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "even?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "1")))
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "1"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "even?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0"))))
                                  (and-right
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0")))
                                    (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1")))))
                                (evaluate))))
                          (vacuous))))
                    (and-intro
                      (vacuous)
                      (and-intro
                        (intro
                          (evaluate-with
                            (returns
                              "Elixir.SVBench.EvenOddTest"
                              "even?"
                              ((ev-add (ev-var "k") (ev-int "-1")))
                              (ev-int "1"))
                            (apply
                              (returns
                                "Erlang.erlang"
                                "rem"
                                ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                (ev-int "0"))
                              (and-left
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "even?"
                                    ((ev-add (ev-var "k") (ev-int "-1")))
                                    (ev-int "0")))
                                (and-right
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                      (ev-int "1"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "odd?"
                                      ((ev-add (ev-var "k") (ev-int "-1")))
                                      (ev-int "1")))
                                  (and-right
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "0"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "0")))
                                    (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))))
                              (evaluate))))
                        (and-intro
                          (vacuous)
                          (intro
                            (evaluate-with
                              (returns
                                "Elixir.SVBench.EvenOddTest"
                                "odd?"
                                ((ev-add (ev-var "k") (ev-int "-1")))
                                (ev-int "0"))
                              (apply
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                  (ev-int "0"))
                                (and-left
                                  (and
                                    (implies
                                      (returns
                                        "Erlang.erlang"
                                        "rem"
                                        ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                        (ev-int "1"))
                                      (returns
                                        "Elixir.SVBench.EvenOddTest"
                                        "odd?"
                                        ((ev-add (ev-var "k") (ev-int "-1")))
                                        (ev-int "1")))
                                    (and
                                      (implies
                                        (returns
                                          "Erlang.erlang"
                                          "rem"
                                          ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                          (ev-int "0"))
                                        (returns
                                          "Elixir.SVBench.EvenOddTest"
                                          "even?"
                                          ((ev-add (ev-var "k") (ev-int "-1")))
                                          (ev-int "1")))
                                      (implies
                                        (returns
                                          "Erlang.erlang"
                                          "rem"
                                          ((ev-add (ev-var "k") (ev-int "-1")) (ev-int "2"))
                                          (ev-int "1"))
                                        (returns
                                          "Elixir.SVBench.EvenOddTest"
                                          "even?"
                                          ((ev-add (ev-var "k") (ev-int "-1")))
                                          (ev-int "0")))))
                                  (use-induction-hypothesis (ev-add (ev-var "k") (ev-int "-1"))))
                                (evaluate)))))))))
                (evaluate-with
                  (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "w")) (ev-int "1"))
                  (apply
                    (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "1"))
                    (and-left
                      (and
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "0"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "w")) (ev-int "1")))
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "1"))
                          (returns "Elixir.SVBench.EvenOddTest" "even?" ((ev-var "w")) (ev-int "0"))))
                      (and-right
                        (implies
                          (returns "Erlang.erlang" "rem" ((ev-var "w") (ev-int "2")) (ev-int "0"))
                          (returns "Elixir.SVBench.EvenOddTest" "odd?" ((ev-var "w")) (ev-int "0")))
                        (forall-nonnegative-integer-elim
                          (forall-nonnegative-integer
                            "x"
                            (and
                              (implies
                                (returns
                                  "Erlang.erlang"
                                  "rem"
                                  ((ev-var "x") (ev-int "2"))
                                  (ev-int "0"))
                                (returns
                                  "Elixir.SVBench.EvenOddTest"
                                  "odd?"
                                  ((ev-var "x"))
                                  (ev-int "0")))
                              (and
                                (implies
                                  (returns
                                    "Erlang.erlang"
                                    "rem"
                                    ((ev-var "x") (ev-int "2"))
                                    (ev-int "1"))
                                  (returns
                                    "Elixir.SVBench.EvenOddTest"
                                    "odd?"
                                    ((ev-var "x"))
                                    (ev-int "1")))
                                (and
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-var "x") (ev-int "2"))
                                      (ev-int "0"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "even?"
                                      ((ev-var "x"))
                                      (ev-int "1")))
                                  (implies
                                    (returns
                                      "Erlang.erlang"
                                      "rem"
                                      ((ev-var "x") (ev-int "2"))
                                      (ev-int "1"))
                                    (returns
                                      "Elixir.SVBench.EvenOddTest"
                                      "even?"
                                      ((ev-var "x"))
                                      (ev-int "0")))))))
                          (ev-var "w")
                          (hypothesis))))
                    (evaluate))))))))
      (forall-integer-elim
        (forall-integer
          "z"
          (implies
            (returns
              "Elixir.SVBench.EvenOddTest"
              "evenodd01_1:requires"
              ((ev-var "z"))
              (ev-atom "true"))
            (returns
              "Elixir.SVBench.EvenOddTest"
              "evenodd01_1:ensures"
              ((ev-var "z"))
              (ev-atom "true"))))
        (ev-var "n")
        (hypothesis))))
  (vacuous))
