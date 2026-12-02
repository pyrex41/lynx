  "return" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "values" "span"])
         Values (sr.array (sr.get Node "values"))
         Width (sr.require (= (length Values) (sc.result-width Env)) "return arity mismatch")
      (sc.values! Values Env))
