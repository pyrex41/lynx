  "stacktrace" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "exception" "span"])
      (sc.exception! (sr.get Node "exception") Env))
