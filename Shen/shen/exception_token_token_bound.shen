(define sc.token-bound?
  _ [] -> false
  Id [Id | _] -> false
  Id [[Id [sc-exception-token]] | _] -> true
  Id [_ | More] -> (sc.token-bound? Id More))
