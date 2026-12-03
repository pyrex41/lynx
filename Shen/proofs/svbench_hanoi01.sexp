(cases-integer "n"
  (returns
    (with-aux
      (forall-nonnegative-integer "a"
        (exists-nonnegative-integer "b"
          (and
            (returns "Elixir.SVBench.HanoiTest" "hanoi"
              ((ev-add (ev-var "a") (ev-int "1")))
              (ev-var "b"))
            (forall "x"
              (forall "y"
                (forall "z"
                  (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                    ((ev-add (ev-var "a") (ev-int "1")) (ev-var "x") (ev-var "y") (ev-var "z"))
                    (ev-var "b"))))))))
      (induct-nonnegative-integer "p"
        (exists-nonnegative-integer-intro
          (ev-int "1")
          (and-intro
            (normalize-return (evaluate-known))
            (forall-intro "X" (forall-intro "Y" (forall-intro "Z" (normalize-return (evaluate-known)))))))
        (exists-nonnegative-integer-elim
          (exists-nonnegative-integer "b"
            (and
              (returns "Elixir.SVBench.HanoiTest" "hanoi"
                ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
                (ev-var "b"))
              (forall "x"
                (forall "y"
                  (forall "z"
                    (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                      ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                       (ev-var "x")
                       (ev-var "y")
                       (ev-var "z"))
                      (ev-var "b"))))))) "w"
          (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
          (exists-nonnegative-integer-intro
            (ev-add (ev-mul (ev-int "2") (ev-var "w")) (ev-int "1"))
            (and-intro
              (normalize-return
                (evaluate-with
                  (returns "Elixir.SVBench.HanoiTest" "hanoi"
                    ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
                    (ev-var "w"))
                  (and-left
                    (forall "x"
                      (forall "y"
                        (forall "z"
                          (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                            ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                             (ev-var "x")
                             (ev-var "y")
                             (ev-var "z"))
                            (ev-var "w")))))
                    (hypothesis))))
              (forall-intro "X"
                (forall-intro "Y"
                  (forall-intro "Z"
                    (normalize-return
                      (with-fact
                        (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                          ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                           (ev-var "X")
                           (ev-var "Z")
                           (ev-var "Y"))
                          (ev-var "w"))
                        (forall-elim-many
                          (forall "x"
                            (forall "y"
                              (forall "z"
                                (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                                  ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                                   (ev-var "x")
                                   (ev-var "y")
                                   (ev-var "z"))
                                  (ev-var "w")))))
                          ((ev-var "X") (ev-var "Z") (ev-var "Y"))
                          (and-right
                            (returns "Elixir.SVBench.HanoiTest" "hanoi"
                              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
                              (ev-var "w"))
                            (hypothesis)))
                        (evaluate-with
                          (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                            ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                             (ev-var "Z")
                             (ev-var "Y")
                             (ev-var "X"))
                            (ev-var "w"))
                          (forall-elim-many
                            (forall "x"
                              (forall "y"
                                (forall "z"
                                  (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                                    ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1"))
                                     (ev-var "x")
                                     (ev-var "y")
                                     (ev-var "z"))
                                    (ev-var "w")))))
                            ((ev-var "Z") (ev-var "Y") (ev-var "X"))
                            (and-right
                              (returns "Elixir.SVBench.HanoiTest" "hanoi"
                                ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
                                (ev-var "w"))
                              (hypothesis)))))))))))))
      (cases-integer-bound "n" "1"
        (vacuous)
        (intro
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (and
                (returns "Elixir.SVBench.HanoiTest" "hanoi"
                  ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1")))
                  (ev-var "b"))
                (forall "x"
                  (forall "y"
                    (forall "z"
                      (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                        ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1"))
                         (ev-var "x")
                         (ev-var "y")
                         (ev-var "z"))
                        (ev-var "b"))))))) "u"
            (forall-elim-many
              (forall-nonnegative-integer "a"
                (exists-nonnegative-integer "b"
                  (and
                    (returns "Elixir.SVBench.HanoiTest" "hanoi"
                      ((ev-add (ev-var "a") (ev-int "1")))
                      (ev-var "b"))
                    (forall "x"
                      (forall "y"
                        (forall "z"
                          (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                            ((ev-add (ev-var "a") (ev-int "1")) (ev-var "x") (ev-var "y") (ev-var "z"))
                            (ev-var "b"))))))))
              ((ev-add (ev-var "n") (ev-int "-1")))
              (hypothesis))
            (with-fact
              (returns "Elixir.SVBench.HanoiTest" "hanoi"
                ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1")))
                (ev-var "u"))
              (and-left
                (forall "x"
                  (forall "y"
                    (forall "z"
                      (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                        ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1"))
                         (ev-var "x")
                         (ev-var "y")
                         (ev-var "z"))
                        (ev-var "u")))))
                (hypothesis))
              (evaluate-with
                (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                  ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1"))
                   (ev-int "1")
                   (ev-int "3")
                   (ev-int "2"))
                  (ev-var "u"))
                (forall-elim-many
                  (forall "x"
                    (forall "y"
                      (forall "z"
                        (returns "Elixir.SVBench.HanoiTest" "apply_hanoi"
                          ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1"))
                           (ev-var "x")
                           (ev-var "y")
                           (ev-var "z"))
                          (ev-var "u")))))
                  ((ev-int "1") (ev-int "3") (ev-int "2"))
                  (and-right
                    (returns "Elixir.SVBench.HanoiTest" "hanoi"
                      ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1")))
                      (ev-var "u"))
                    (hypothesis))))))))))
  (vacuous))
