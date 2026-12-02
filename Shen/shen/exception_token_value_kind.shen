(define sc.value-kind!
  "var" Node Env ->
    (let Id (sr.binder Node)
         Bound (sr.require (sr.term-bound? Id Env) "unbound source variable or raw exception used as a term")
      true)
  "cons" Node Env ->
    (let F (sr.fields! Node ["kind" "head" "tail" "span"])
      (and (sc.value! (sr.get Node "head") Env)
           (sc.value! (sr.get Node "tail") Env)))
  Kind Node Env -> (sr.value-kind! Kind Node Env))
