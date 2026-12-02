  "stacktrace" Node Env _ _ _ _ ->
    (sc.stacktrace (sr.eval-value (sr.get Node "exception") Env))
