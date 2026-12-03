(cases-integer "x"
  (returns
    (with-aux
      (forall-nonnegative-integer "a"
        (exists-nonnegative-integer "b"
          (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
            ((ev-add (ev-var "a") (ev-int "9")))
            (ev-add (ev-var "b") (ev-int "34")))))
      (induct-nonnegative-integer-from-two-strong "p"
        (exists-nonnegative-integer-intro (ev-int "0") (normalize-return (evaluate-known)))
        (exists-nonnegative-integer-intro (ev-int "21") (normalize-return (evaluate-known)))
        (exists-nonnegative-integer-elim
          (exists-nonnegative-integer "b"
            (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "9")))
              (ev-add (ev-var "b") (ev-int "34")))) "u"
          (use-strong-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-int "9")))
                (ev-add (ev-var "b") (ev-int "34")))) "w"
            (use-strong-induction-hypothesis (ev-add (ev-var "p") (ev-int "-2")))
            (exists-nonnegative-integer-intro
              (ev-add (ev-var "u") (ev-add (ev-int "34") (ev-var "w")))
              (normalize-return
                (with-fact
                  (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                    ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "9")))
                    (ev-add (ev-var "u") (ev-int "34")))
                  (hypothesis)
                  (evaluate-with
                    (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                      ((ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-int "9")))
                      (ev-add (ev-var "w") (ev-int "34")))
                    (hypothesis))))))))
      (cases-integer-bound "x" "9"
        (intro (evaluate-known))
        (intro
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "x") (ev-int "-9")) (ev-int "9")))
                (ev-add (ev-var "b") (ev-int "34")))) "r"
            (forall-elim-many
              (forall-nonnegative-integer "a"
                (exists-nonnegative-integer "b"
                  (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                    ((ev-add (ev-var "a") (ev-int "9")))
                    (ev-add (ev-var "b") (ev-int "34")))))
              ((ev-add (ev-var "x") (ev-int "-9")))
              (hypothesis))
            (evaluate-with
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "x") (ev-int "-9")) (ev-int "9")))
                (ev-add (ev-var "r") (ev-int "34")))
              (hypothesis)))))))
  (vacuous))
