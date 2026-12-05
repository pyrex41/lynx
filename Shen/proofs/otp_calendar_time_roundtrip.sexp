(cases-integer "hour"
  (cases-integer-bound "hour" "0" (vacuous)
    (cases-integer-bound "hour" "24"
      (cases-integer "minute"
        (cases-integer-bound "minute" "0" (vacuous)
          (cases-integer-bound "minute" "60"
            (cases-integer "second"
              (cases-integer-bound "second" "0" (vacuous)
                (cases-integer-bound "second" "60" (normalize) (vacuous)))
              (vacuous))
            (vacuous)))
        (vacuous))
      (vacuous)))
  (vacuous))
