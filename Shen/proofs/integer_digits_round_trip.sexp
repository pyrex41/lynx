(cases-integer "integer"
  (cases-integer "base"
    (cases-integer-bound "base" "2"
      (vacuous)
      (returns (intro (quotient-induction
        (digits (ev-var (integer-tdiv (ev-var "integer") (ev-var "base"))) (ev-var "base"))
        (undigits (ev-var "tail") (ev-var "base"))))))
    (vacuous))
  (vacuous))
