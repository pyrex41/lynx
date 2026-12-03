(cases-integer "x"
 (returns
  (intro
   (with-aux
    (forall-nonpositive-integer "n"
     (returns "Elixir.SVBench.McCarthy91Test" "f91"
      ((ev-add (ev-var "n") (ev-int "101"))) (ev-int "91")))
    (induct-nonpositive-integer "p"
     (normalize-return (evaluate-known))
     (cases-integer-bound "p" "-11"
      (with-fact
       (returns "Elixir.SVBench.McCarthy91Test" "f91"
        ((ev-add (ev-add (ev-var "p") (ev-int "11")) (ev-int "101"))) (ev-int "91"))
       (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "11")))
       (evaluate-with
        (returns "Elixir.SVBench.McCarthy91Test" "f91" ((ev-int "91")) (ev-int "91"))
        (evaluate-known)))
      (evaluate-with
       (returns "Elixir.SVBench.McCarthy91Test" "f91"
        ((ev-add (ev-add (ev-var "p") (ev-int "1")) (ev-int "101"))) (ev-int "91"))
       (use-induction-hypothesis (ev-add (ev-var "p") (ev-int "1"))))))
    (cases-integer-bound "x" "102"
     (evaluate-with
      (returns "Elixir.SVBench.McCarthy91Test" "f91"
       ((ev-add (ev-add (ev-var "x") (ev-int "-101")) (ev-int "101"))) (ev-int "91"))
      (forall-nonpositive-integer-elim
       (forall-nonpositive-integer "n"
        (returns "Elixir.SVBench.McCarthy91Test" "f91"
         ((ev-add (ev-var "n") (ev-int "101"))) (ev-int "91")))
       (ev-add (ev-var "x") (ev-int "-101")) (hypothesis)))
     (evaluate)))))
 (vacuous))
