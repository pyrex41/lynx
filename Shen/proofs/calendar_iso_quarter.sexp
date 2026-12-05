(cases-integer "year"
  (cases-integer "month"
    (cases-integer-bound "month" "1" (vacuous)
      (cases-integer-bound "month" "13"
        (cases-integer "day"
          (cases-integer-bound "day" "1" (vacuous)
            (cases-integer-bound "day" "32"
              (cases-integer-bound "month" "7"
                (cases-integer-bound "month" "4"
                  (cases-integer-bound "month" "2" (normalize)
                    (cases-integer-bound "month" "3" (normalize) (normalize)))
                  (cases-integer-bound "month" "5" (normalize)
                    (cases-integer-bound "month" "6" (normalize) (normalize))))
                (cases-integer-bound "month" "10"
                  (cases-integer-bound "month" "8" (normalize)
                    (cases-integer-bound "month" "9" (normalize) (normalize)))
                  (cases-integer-bound "month" "11" (normalize)
                    (cases-integer-bound "month" "12" (normalize) (normalize)))))
              (vacuous)))
          (vacuous))
        (vacuous)))
    (vacuous))
  (vacuous))
