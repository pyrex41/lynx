(cases-integer "n"
  (returns
    (with-aux
      (forall-nonnegative-integer "a"
        (exists-nonnegative-integer "b"
          (returns "Elixir.SVBench.HanoiTest" "hanoi"
            ((ev-add (ev-var "a") (ev-int "1")))
            (ev-add (ev-var "a") (ev-add (ev-var "b") (ev-int "1"))))))
      (induct-nonnegative-integer "p"
        (exists-nonnegative-integer-intro (ev-int "0") (normalize-return (evaluate-known)))
        (exists-nonnegative-integer-elim
          (exists-nonnegative-integer "b"
            (returns "Elixir.SVBench.HanoiTest" "hanoi"
              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
              (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-add (ev-var "b") (ev-int "1")))))
          "w"
          (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
          (exists-nonnegative-integer-intro
            (ev-add (ev-var "w") (ev-add (ev-var "p") (ev-var "w")))
            (normalize-return
              (evaluate-with
                (returns "Elixir.SVBench.HanoiTest" "hanoi"
                  ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "1")))
                  (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-add (ev-var "w") (ev-int "1"))))
                (hypothesis))))))
      (cases-integer-bound "n" "1"
        (vacuous)
        (intro
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (returns "Elixir.SVBench.HanoiTest" "hanoi"
                ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1")))
                (ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-add (ev-var "b") (ev-int "1")))))
            "u"
            (forall-elim-many
              (forall-nonnegative-integer "a"
                (exists-nonnegative-integer "b"
                  (returns "Elixir.SVBench.HanoiTest" "hanoi"
                    ((ev-add (ev-var "a") (ev-int "1")))
                    (ev-add (ev-var "a") (ev-add (ev-var "b") (ev-int "1"))))))
              ((ev-add (ev-var "n") (ev-int "-1")))
              (hypothesis))
            (evaluate-with
              (returns "Elixir.SVBench.HanoiTest" "hanoi"
                ((ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-int "1")))
                (ev-add (ev-add (ev-var "n") (ev-int "-1")) (ev-add (ev-var "u") (ev-int "1"))))
              (hypothesis)))))))
  (vacuous))
