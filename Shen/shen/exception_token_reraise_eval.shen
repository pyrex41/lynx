  "reraise" Node Env _ _ _ _ ->
    (sc.reraise (sr.eval-value (sr.get Node "exception") Env)
                (sr.eval-value (sr.get Node "reason") Env))
