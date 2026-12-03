(cases-list "list" "head" "tail"
  (apply-returns (intro (evaluate)))
  (cases-list "tail" "second" "rest"
    (apply-returns (intro (evaluate)))
    (apply-vacuous)
    (apply-vacuous))
  (apply-vacuous))
