(cases-tuple "queue" ("rear" "front")
  (cases-list "rear" "rhead" "rtail"
    (cases-list "front" "fhead" "ftail"
      (normalize)
      (cases-list "ftail" "fnext" "frest" (normalize) (normalize) (normalize))
      (vacuous))
    (cases-list "front" "fhead" "ftail"
      (cases-list "rtail" "rnext" "rrest" (normalize) (normalize) (normalize))
      (normalize)
      (vacuous))
    (cases-list "front" "fhead" "ftail" (vacuous) (vacuous) (vacuous)))
  (vacuous))
