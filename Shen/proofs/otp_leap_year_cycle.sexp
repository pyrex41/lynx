(cases-integer "year"
  (cases-integer-sign "year"
    (vacuous)
    (cases-remainder-bound "year" "4"
      (cases-remainder-bound "year" "100"
        (cases-remainder-bound "year" "400" (normalize) (normalize))
        (cases-remainder-bound "year" "400" (normalize) (normalize)))
      (cases-remainder-bound "year" "100"
        (cases-remainder-bound "year" "400" (normalize) (normalize))
        (cases-remainder-bound "year" "400" (normalize) (normalize)))))
  (vacuous))
