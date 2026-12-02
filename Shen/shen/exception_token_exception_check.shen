(define sc.exception!
  Node Env ->
    (let Id (sr.binder Node)
      (sr.require (sc.token-bound? Id Env)
                  "raw exception token is not in scope")))
