(cases-integer "x"
  (returns
    (with-aux
      (forall-nonnegative-integer "a"
        (exists-nonnegative-integer "b"
          (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
            ((ev-add (ev-var "a") (ev-int "3")))
            (ev-add (ev-var "a") (ev-add (ev-var "b") (ev-int "2"))))))
      (induct-nonnegative-integer-from-two-strong "p"
        (exists-nonnegative-integer-intro (ev-int "0") (normalize-return (evaluate-known)))
        (exists-nonnegative-integer-intro (ev-int "0") (normalize-return (evaluate-known)))
        (exists-nonnegative-integer-elim
          (exists-nonnegative-integer "b"
            (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
              ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "3")))
              (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-add (ev-var "b") (ev-int "2"))))) "u"
          (use-strong-induction-hypothesis (ev-add (ev-var "p") (ev-int "-1")))
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-int "3")))
                (ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-add (ev-var "b") (ev-int "2"))))) "w"
            (use-strong-induction-hypothesis (ev-add (ev-var "p") (ev-int "-2")))
            (exists-nonnegative-integer-intro
              (ev-add (ev-var "u") (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-var "w")))
              (normalize-return
                (with-fact
                  (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                    ((ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-int "3")))
                    (ev-add (ev-add (ev-var "p") (ev-int "-1")) (ev-add (ev-var "u") (ev-int "2"))))
                  (hypothesis)
                  (with-fact
                    (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                      ((ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-int "3")))
                      (ev-add (ev-add (ev-var "p") (ev-int "-2")) (ev-add (ev-var "w") (ev-int "2"))))
                    (hypothesis)
                    (evaluate-integer-normalized))))))))
      (cases-integer-bound "x" "3"
        (cases-integer-bound "x" "1"
          (intro (evaluate-known))
          (cases-integer-bound "x" "2" (intro (evaluate-known)) (intro (evaluate-known))))
        (intro
          (exists-nonnegative-integer-elim
            (exists-nonnegative-integer "b"
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "x") (ev-int "-3")) (ev-int "3")))
                (ev-add (ev-add (ev-var "x") (ev-int "-3")) (ev-add (ev-var "b") (ev-int "2"))))) "r"
            (forall-elim-many
              (forall-nonnegative-integer "a"
                (exists-nonnegative-integer "b"
                  (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                    ((ev-add (ev-var "a") (ev-int "3")))
                    (ev-add (ev-var "a") (ev-add (ev-var "b") (ev-int "2"))))))
              ((ev-add (ev-var "x") (ev-int "-3")))
              (hypothesis))
            (evaluate-with
              (returns "Elixir.SVBench.FibonacciTest" "fibonacci"
                ((ev-add (ev-add (ev-var "x") (ev-int "-3")) (ev-int "3")))
                (ev-add (ev-add (ev-var "x") (ev-int "-3")) (ev-add (ev-var "r") (ev-int "2"))))
              (hypothesis)))))))
  (vacuous))
