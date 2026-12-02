(define sc.after-try
  [ok V] Node Env Files Module Context Fuel ->
    (sc.eval (sr.get Node "body")
      (sc.bind-results (sr.array (sr.get Node "vars")) [V] Env)
      Files Module Context Fuel)
  [values Values] Node Env Files Module Context Fuel ->
    (sc.eval (sr.get Node "body")
      (sc.bind-results (sr.array (sr.get Node "vars")) Values Env)
      Files Module Context Fuel)
  [error Class Reason] Node Env Files Module Context Fuel ->
    (let EV (sr.array (sr.get Node "exception_vars"))
         C [ev-atom Class]
         R Reason
         E [ev-exception Class Reason]
         Bindings (if (= (length EV) 3)
           [[(sr.binder (hd EV)) C]
            [(sr.binder (hd (tl EV))) R]
            [(sr.binder (hd (tl (tl EV)))) E]]
           [[(sr.binder (hd EV)) C] [(sr.binder (hd (tl EV))) R]])
      (sc.eval (sr.get Node "handler")
        (append Bindings Env)
        Files Module Context Fuel))
  R _ _ _ _ _ _ -> R)
