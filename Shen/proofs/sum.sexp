(("Erlang.sum.laws" "sum_empty" 0 (normalize))
 ("Erlang.sum.laws" "sum_singleton" 1
   (cases-integer "x" (normalize) (vacuous)))
 ("Erlang.sum.laws" "sum_empty_again" 0
   (use "Erlang.sum.laws" "sum_empty" 0)))
