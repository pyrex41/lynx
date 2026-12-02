  "raise_dynamic" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "class" "reason" "exception" "span"])
      (and (sc.value! (sr.get Node "class") Env)
        (and (sc.value! (sr.get Node "reason") Env)
             (sc.exception! (sr.get Node "exception") Env))))
