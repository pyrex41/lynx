(cases-tuple "queue" ("rear" "front")
  (cases-list "rear" "rhead" "rtail"
    (cases-list "front" "fhead" "ftail" (normalize) (normalize) (vacuous))
    (cases-list "front" "fhead" "ftail" (normalize) (normalize) (vacuous))
    (cases-list "front" "fhead" "ftail" (vacuous) (vacuous) (vacuous)))
  (vacuous))
