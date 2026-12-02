(returns
  (with-aux
    (forall
      "input"
      (implies
        (returns "Elixir.SumProofsTest" "is_integer_list" ((ev-var "input")) (ev-atom "true"))
        (exists-integer
          "subtotal"
          (and
            (returns "Elixir.SumProofsTest" "sum" ((ev-var "input")) (ev-var "subtotal"))
            (forall
              "right"
              (forall-integer
                "total"
                (implies
                  (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                  (exists
                    "joined"
                    (and
                      (returns
                        "Erlang.erlang"
                        "++"
                        ((ev-var "input") (ev-var "right"))
                        (ev-var "joined"))
                      (returns
                        "Elixir.SumProofsTest"
                        "sum"
                        ((ev-var "joined"))
                        (ev-add (ev-var "subtotal") (ev-var "total"))))))))))))
    (induct-list
      "head"
      "tail"
      (intro
        (exists-integer-intro
          (ev-int "0")
          (and-intro
            (evaluate-known)
            (forall-intro
              "q"
              (forall-integer-intro
                "z"
                (intro
                  (exists-intro
                    (ev-var "q")
                    (and-intro (evaluate-known) (normalize-return (hypothesis))))))))))
      (intro
        (with-integer
          "head"
          (andalso-part
            "left"
            (returns
              "Elixir.SumProofsTest"
              "is_integer_list"
              ((ev-cons (ev-var "head") (ev-var "tail")))
              (ev-atom "true"))
            (hypothesis))
          (exists-integer-elim
            (exists-integer
              "subtotal"
              (and
                (returns "Elixir.SumProofsTest" "sum" ((ev-var "tail")) (ev-var "subtotal"))
                (forall
                  "right"
                  (forall-integer
                    "total"
                    (implies
                      (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                      (exists
                        "joined"
                        (and
                          (returns
                            "Erlang.erlang"
                            "++"
                            ((ev-var "tail") (ev-var "right"))
                            (ev-var "joined"))
                          (returns
                            "Elixir.SumProofsTest"
                            "sum"
                            ((ev-var "joined"))
                            (ev-add (ev-var "subtotal") (ev-var "total"))))))))))
            "sv"
            (apply
              (returns "Elixir.SumProofsTest" "is_integer_list" ((ev-var "tail")) (ev-atom "true"))
              (hypothesis)
              (andalso-part
                "right"
                (returns
                  "Elixir.SumProofsTest"
                  "is_integer_list"
                  ((ev-cons (ev-var "head") (ev-var "tail")))
                  (ev-atom "true"))
                (hypothesis)))
            (exists-integer-intro
              (ev-add (ev-var "head") (ev-var "sv"))
              (and-intro
                (with-fact
                  (returns "Elixir.SumProofsTest" "sum" ((ev-var "tail")) (ev-var "sv"))
                  (and-left
                    (forall
                      "right"
                      (forall-integer
                        "total"
                        (implies
                          (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                          (exists
                            "joined"
                            (and
                              (returns
                                "Erlang.erlang"
                                "++"
                                ((ev-var "tail") (ev-var "right"))
                                (ev-var "joined"))
                              (returns
                                "Elixir.SumProofsTest"
                                "sum"
                                ((ev-var "joined"))
                                (ev-add (ev-var "sv") (ev-var "total"))))))))
                    (hypothesis))
                  (evaluate-known))
                (forall-intro
                  "q"
                  (forall-integer-intro
                    "z"
                    (intro
                      (exists-elim
                        (exists
                          "joined"
                          (and
                            (returns
                              "Erlang.erlang"
                              "++"
                              ((ev-var "tail") (ev-var "q"))
                              (ev-var "joined"))
                            (returns
                              "Elixir.SumProofsTest"
                              "sum"
                              ((ev-var "joined"))
                              (ev-add (ev-var "sv") (ev-var "z")))))
                        "j"
                        (apply
                          (returns "Elixir.SumProofsTest" "sum" ((ev-var "q")) (ev-var "z"))
                          (forall-integer-elim
                            (forall-integer
                              "total"
                              (implies
                                (returns
                                  "Elixir.SumProofsTest"
                                  "sum"
                                  ((ev-var "q"))
                                  (ev-var "total"))
                                (exists
                                  "joined"
                                  (and
                                    (returns
                                      "Erlang.erlang"
                                      "++"
                                      ((ev-var "tail") (ev-var "q"))
                                      (ev-var "joined"))
                                    (returns
                                      "Elixir.SumProofsTest"
                                      "sum"
                                      ((ev-var "joined"))
                                      (ev-add (ev-var "sv") (ev-var "total")))))))
                            (ev-var "z")
                            (forall-elim
                              (forall
                                "right"
                                (forall-integer
                                  "total"
                                  (implies
                                    (returns
                                      "Elixir.SumProofsTest"
                                      "sum"
                                      ((ev-var "right"))
                                      (ev-var "total"))
                                    (exists
                                      "joined"
                                      (and
                                        (returns
                                          "Erlang.erlang"
                                          "++"
                                          ((ev-var "tail") (ev-var "right"))
                                          (ev-var "joined"))
                                        (returns
                                          "Elixir.SumProofsTest"
                                          "sum"
                                          ((ev-var "joined"))
                                          (ev-add (ev-var "sv") (ev-var "total"))))))))
                              (ev-var "q")
                              (and-right
                                (returns
                                  "Elixir.SumProofsTest"
                                  "sum"
                                  ((ev-var "tail"))
                                  (ev-var "sv"))
                                (hypothesis))))
                          (hypothesis))
                        (exists-intro
                          (ev-cons (ev-var "head") (ev-var "j"))
                          (and-intro
                            (with-fact
                              (returns
                                "Erlang.erlang"
                                "++"
                                ((ev-var "tail") (ev-var "q"))
                                (ev-var "j"))
                              (and-left
                                (returns
                                  "Elixir.SumProofsTest"
                                  "sum"
                                  ((ev-var "j"))
                                  (ev-add (ev-var "sv") (ev-var "z")))
                                (hypothesis))
                              (evaluate-known))
                            (with-fact
                              (returns
                                "Elixir.SumProofsTest"
                                "sum"
                                ((ev-var "j"))
                                (ev-add (ev-var "sv") (ev-var "z")))
                              (and-right
                                (returns
                                  "Erlang.erlang"
                                  "++"
                                  ((ev-var "tail") (ev-var "q"))
                                  (ev-var "j"))
                                (hypothesis))
                              (normalize-return (evaluate-known))))))))))))))
      (vacuous))
    (intro
      (exists-integer-elim
        (exists-integer
          "subtotal"
          (and
            (returns "Elixir.SumProofsTest" "sum" ((ev-var "l")) (ev-var "subtotal"))
            (forall
              "right"
              (forall-integer
                "total"
                (implies
                  (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                  (exists
                    "joined"
                    (and
                      (returns
                        "Erlang.erlang"
                        "++"
                        ((ev-var "l") (ev-var "right"))
                        (ev-var "joined"))
                      (returns
                        "Elixir.SumProofsTest"
                        "sum"
                        ((ev-var "joined"))
                        (ev-add (ev-var "subtotal") (ev-var "total"))))))))))
        "ls"
        (apply
          (returns "Elixir.SumProofsTest" "is_integer_list" ((ev-var "l")) (ev-atom "true"))
          (forall-elim
            (forall
              "input"
              (implies
                (returns
                  "Elixir.SumProofsTest"
                  "is_integer_list"
                  ((ev-var "input"))
                  (ev-atom "true"))
                (exists-integer
                  "subtotal"
                  (and
                    (returns "Elixir.SumProofsTest" "sum" ((ev-var "input")) (ev-var "subtotal"))
                    (forall
                      "right"
                      (forall-integer
                        "total"
                        (implies
                          (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                          (exists
                            "joined"
                            (and
                              (returns
                                "Erlang.erlang"
                                "++"
                                ((ev-var "input") (ev-var "right"))
                                (ev-var "joined"))
                              (returns
                                "Elixir.SumProofsTest"
                                "sum"
                                ((ev-var "joined"))
                                (ev-add (ev-var "subtotal") (ev-var "total"))))))))))))
            (ev-var "l")
            (hypothesis))
          (andalso-part
            "left"
            (returns
              "Elixir.SumProofsTest"
              "sum_append:requires"
              ((ev-var "l") (ev-var "r"))
              (ev-atom "true"))
            (hypothesis)))
        (exists-integer-elim
          (exists-integer
            "subtotal"
            (and
              (returns "Elixir.SumProofsTest" "sum" ((ev-var "r")) (ev-var "subtotal"))
              (forall
                "right"
                (forall-integer
                  "total"
                  (implies
                    (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                    (exists
                      "joined"
                      (and
                        (returns
                          "Erlang.erlang"
                          "++"
                          ((ev-var "r") (ev-var "right"))
                          (ev-var "joined"))
                        (returns
                          "Elixir.SumProofsTest"
                          "sum"
                          ((ev-var "joined"))
                          (ev-add (ev-var "subtotal") (ev-var "total"))))))))))
          "rs"
          (apply
            (returns "Elixir.SumProofsTest" "is_integer_list" ((ev-var "r")) (ev-atom "true"))
            (forall-elim
              (forall
                "input"
                (implies
                  (returns
                    "Elixir.SumProofsTest"
                    "is_integer_list"
                    ((ev-var "input"))
                    (ev-atom "true"))
                  (exists-integer
                    "subtotal"
                    (and
                      (returns "Elixir.SumProofsTest" "sum" ((ev-var "input")) (ev-var "subtotal"))
                      (forall
                        "right"
                        (forall-integer
                          "total"
                          (implies
                            (returns
                              "Elixir.SumProofsTest"
                              "sum"
                              ((ev-var "right"))
                              (ev-var "total"))
                            (exists
                              "joined"
                              (and
                                (returns
                                  "Erlang.erlang"
                                  "++"
                                  ((ev-var "input") (ev-var "right"))
                                  (ev-var "joined"))
                                (returns
                                  "Elixir.SumProofsTest"
                                  "sum"
                                  ((ev-var "joined"))
                                  (ev-add (ev-var "subtotal") (ev-var "total"))))))))))))
              (ev-var "r")
              (hypothesis))
            (andalso-part
              "right"
              (returns
                "Elixir.SumProofsTest"
                "sum_append:requires"
                ((ev-var "l") (ev-var "r"))
                (ev-atom "true"))
              (hypothesis)))
          (exists-elim
            (exists
              "joined"
              (and
                (returns "Erlang.erlang" "++" ((ev-var "l") (ev-var "r")) (ev-var "joined"))
                (returns
                  "Elixir.SumProofsTest"
                  "sum"
                  ((ev-var "joined"))
                  (ev-add (ev-var "ls") (ev-var "rs")))))
            "jn"
            (apply
              (returns "Elixir.SumProofsTest" "sum" ((ev-var "r")) (ev-var "rs"))
              (forall-integer-elim
                (forall-integer
                  "total"
                  (implies
                    (returns "Elixir.SumProofsTest" "sum" ((ev-var "r")) (ev-var "total"))
                    (exists
                      "joined"
                      (and
                        (returns "Erlang.erlang" "++" ((ev-var "l") (ev-var "r")) (ev-var "joined"))
                        (returns
                          "Elixir.SumProofsTest"
                          "sum"
                          ((ev-var "joined"))
                          (ev-add (ev-var "ls") (ev-var "total")))))))
                (ev-var "rs")
                (forall-elim
                  (forall
                    "right"
                    (forall-integer
                      "total"
                      (implies
                        (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                        (exists
                          "joined"
                          (and
                            (returns
                              "Erlang.erlang"
                              "++"
                              ((ev-var "l") (ev-var "right"))
                              (ev-var "joined"))
                            (returns
                              "Elixir.SumProofsTest"
                              "sum"
                              ((ev-var "joined"))
                              (ev-add (ev-var "ls") (ev-var "total"))))))))
                  (ev-var "r")
                  (and-right
                    (returns "Elixir.SumProofsTest" "sum" ((ev-var "l")) (ev-var "ls"))
                    (hypothesis))))
              (and-left
                (forall
                  "right"
                  (forall-integer
                    "total"
                    (implies
                      (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                      (exists
                        "joined"
                        (and
                          (returns
                            "Erlang.erlang"
                            "++"
                            ((ev-var "r") (ev-var "right"))
                            (ev-var "joined"))
                          (returns
                            "Elixir.SumProofsTest"
                            "sum"
                            ((ev-var "joined"))
                            (ev-add (ev-var "rs") (ev-var "total"))))))))
                (hypothesis)))
            (with-fact
              (returns "Elixir.SumProofsTest" "sum" ((ev-var "l")) (ev-var "ls"))
              (and-left
                (forall
                  "right"
                  (forall-integer
                    "total"
                    (implies
                      (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                      (exists
                        "joined"
                        (and
                          (returns
                            "Erlang.erlang"
                            "++"
                            ((ev-var "l") (ev-var "right"))
                            (ev-var "joined"))
                          (returns
                            "Elixir.SumProofsTest"
                            "sum"
                            ((ev-var "joined"))
                            (ev-add (ev-var "ls") (ev-var "total"))))))))
                (hypothesis))
              (with-fact
                (returns "Elixir.SumProofsTest" "sum" ((ev-var "r")) (ev-var "rs"))
                (and-left
                  (forall
                    "right"
                    (forall-integer
                      "total"
                      (implies
                        (returns "Elixir.SumProofsTest" "sum" ((ev-var "right")) (ev-var "total"))
                        (exists
                          "joined"
                          (and
                            (returns
                              "Erlang.erlang"
                              "++"
                              ((ev-var "r") (ev-var "right"))
                              (ev-var "joined"))
                            (returns
                              "Elixir.SumProofsTest"
                              "sum"
                              ((ev-var "joined"))
                              (ev-add (ev-var "rs") (ev-var "total"))))))))
                  (hypothesis))
                (with-fact
                  (returns "Erlang.erlang" "++" ((ev-var "l") (ev-var "r")) (ev-var "jn"))
                  (and-left
                    (returns
                      "Elixir.SumProofsTest"
                      "sum"
                      ((ev-var "jn"))
                      (ev-add (ev-var "ls") (ev-var "rs")))
                    (hypothesis))
                  (with-fact
                    (returns
                      "Elixir.SumProofsTest"
                      "sum"
                      ((ev-var "jn"))
                      (ev-add (ev-var "ls") (ev-var "rs")))
                    (and-right
                      (returns "Erlang.erlang" "++" ((ev-var "l") (ev-var "r")) (ev-var "jn"))
                      (hypothesis))
                    (evaluate)))))))))))
