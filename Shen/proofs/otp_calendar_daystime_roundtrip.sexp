(cases-integer "seconds"
  (cases-integer-expression-relation
    (ev-var (integer-trem (ev-var "seconds") (ev-int "86400")))
    (ev-int "0")
    (normalize)
    (normalize))
  (vacuous))
