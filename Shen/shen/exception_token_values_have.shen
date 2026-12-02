(define sc.values-have-token?
  [] -> false
  [V | Vs] -> (or (sc.has-exception-token? V) (sc.values-have-token? Vs)))
