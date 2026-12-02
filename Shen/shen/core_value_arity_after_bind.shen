(define sr.after-bind
  [ok Value] Binders Body Env Files Module Context Fuel ->
    (sr.eval Body (sc.bind-results Binders [Value] Env) Files Module Context Fuel)
  [values Values] Binders Body Env Files Module Context Fuel ->
    (sr.eval Body (sc.bind-results Binders Values Env) Files Module Context Fuel)
  Result _ _ _ _ _ _ _ -> Result)
