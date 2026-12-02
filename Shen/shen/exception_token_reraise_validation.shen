  "reraise" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "exception" "reason" "span"])
      (and (sc.exception! (sr.get Node "exception") Env)
           (sc.value! (sr.get Node "reason") Env)))
