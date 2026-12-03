(cases-integer "m"
 (cases-integer "n"
  (returns
   (intro
    (with-aux
    (forall-nonnegative-integer "n0"
      (forall-integer "m0"
        (returns "Elixir.SVBench.AdditionTest" "addition"
          ((ev-var "m0") (ev-var "n0"))
          (ev-add (ev-var "m0") (ev-var "n0")))))
    (induct-nonnegative-integer "p"
      (forall-integer-intro "x" (normalize-return (evaluate-known)))
      (forall-integer-intro "x"
        (evaluate-with
          (returns "Elixir.SVBench.AdditionTest" "addition"
            ((ev-add (ev-var "x") (ev-int "1")) (ev-add (ev-var "p") (ev-int "-1")))
            (ev-add (ev-var "x") (ev-var "p")))
          (forall-elim-many
            (forall-integer "m0"
              (returns "Elixir.SVBench.AdditionTest" "addition"
                ((ev-var "m0") (ev-add (ev-var "p") (ev-int "-1")))
                (ev-add (ev-var "m0") (ev-add (ev-var "p") (ev-int "-1")))))
            ((ev-add (ev-var "x") (ev-int "1")))
            (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))))))
    (with-aux
      (forall-nonpositive-integer "n1"
        (forall-integer "m1"
          (returns "Elixir.SVBench.AdditionTest" "addition"
            ((ev-var "m1") (ev-var "n1"))
            (ev-add (ev-var "m1") (ev-var "n1")))))
      (induct-nonpositive-integer "q"
        (forall-integer-intro "y" (normalize-return (evaluate-known)))
        (forall-integer-intro "y"
          (evaluate-with
            (returns "Elixir.SVBench.AdditionTest" "addition"
              ((ev-add (ev-var "y") (ev-int "-1")) (ev-add (ev-var "q") (ev-int "1")))
              (ev-add (ev-var "y") (ev-var "q")))
            (forall-elim-many
              (forall-integer "m1"
                (returns "Elixir.SVBench.AdditionTest" "addition"
                  ((ev-var "m1") (ev-add (ev-var "q") (ev-int "1")))
                  (ev-add (ev-var "m1") (ev-add (ev-var "q") (ev-int "1")))))
              ((ev-add (ev-var "y") (ev-int "-1")))
              (use-induction-hypothesis (ev-add (ev-var "q") (ev-int "1")))))))
      (cases-integer-bound "n" "0"
        (evaluate-with
          (returns "Elixir.SVBench.AdditionTest" "addition"
            ((ev-var "m") (ev-var "n"))
            (ev-add (ev-var "m") (ev-var "n")))
          (forall-elim-many
            (forall-nonpositive-integer "n1"
              (forall-integer "m1"
                (returns "Elixir.SVBench.AdditionTest" "addition"
                  ((ev-var "m1") (ev-var "n1"))
                  (ev-add (ev-var "m1") (ev-var "n1")))))
            ((ev-var "n") (ev-var "m"))
            (hypothesis)))
        (evaluate-with
          (returns "Elixir.SVBench.AdditionTest" "addition"
            ((ev-var "m") (ev-var "n"))
            (ev-add (ev-var "m") (ev-var "n")))
          (forall-elim-many
            (forall-nonnegative-integer "n0"
              (forall-integer "m0"
                (returns "Elixir.SVBench.AdditionTest" "addition"
                  ((ev-var "m0") (ev-var "n0"))
                  (ev-add (ev-var "m0") (ev-var "n0")))))
            ((ev-var "n") (ev-var "m"))
            (hypothesis))))))))
  (vacuous))
 (vacuous))
