  "raise_dynamic" Node Env _ _ _ _ ->
    (let Class (sr.eval-value (sr.get Node "class") Env)
         Reason (sr.eval-value (sr.get Node "reason") Env)
         Exception (sr.eval-value (sr.get Node "exception") Env)
      (sc.dynamic-error Class Reason))
