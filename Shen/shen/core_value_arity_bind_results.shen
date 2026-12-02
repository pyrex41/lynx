(define sc.bind-results
  [] [] Env -> Env
  [Binder | Binders] [Value | Values] Env ->
    (sc.bind-results Binders Values (sr.bind-value Binder Value Env))
  _ _ _ -> (sr.fail "binding arity mismatch after validation"))
