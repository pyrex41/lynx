(define sr.term-bound?
  _ [] -> false
  Id [Id | _] -> true
  Id [[Id [sc-exception-token]] | _] -> false
  Id [_ | More] -> (sr.term-bound? Id More))
