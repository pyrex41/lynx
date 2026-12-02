(define sc.handler-env
  [Class Reason Token] _ ->
    [(sr.binder Class)
     (sr.binder Reason)
     [(sr.binder Token) [sc-exception-token]]]
  [Class Reason] _ -> [(sr.binder Class) (sr.binder Reason)])
