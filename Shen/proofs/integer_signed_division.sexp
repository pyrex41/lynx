(cases-integer "dividend"
  (cases-integer "divisor"
    (cases-integer-bound "divisor" "0"
      (cases-integer-sign "dividend"
        (cases-remainder-bound "dividend" "divisor" "0" (normalize) (normalize))
        (cases-integer-bound "dividend" "1"
          (normalize)
          (cases-remainder-bound "dividend" "divisor" "1" (normalize) (normalize))))
      (cases-integer-bound "divisor" "1"
        (vacuous)
        (cases-integer-sign "dividend"
          (cases-remainder-bound "dividend" "divisor" "0" (normalize) (normalize))
          (cases-integer-bound "dividend" "1"
            (normalize)
            (cases-remainder-bound "dividend" "divisor" "1" (normalize) (normalize))))))
    (vacuous))
  (vacuous))
