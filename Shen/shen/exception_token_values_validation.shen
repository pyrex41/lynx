(define sc.values!
  [] _ -> true
  [N | Ns] Env -> (and (sc.value! N Env) (sc.values! Ns Env)))
