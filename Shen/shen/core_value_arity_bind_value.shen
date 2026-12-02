(define sr.bind-value
  Binder Value Env ->
    (if (= (sr.get Binder "kind") "wildcard") Env
      [[(sr.binder Binder) Value] | Env]))
