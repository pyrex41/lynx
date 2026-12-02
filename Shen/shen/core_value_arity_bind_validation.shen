  "bind" Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "vars" "computation" "body" "span"])
         Variables (sr.array (sr.get Node "vars"))
         B (sc.result-binders Variables)
         Unique (sr.require (sr.unique? B) "duplicate bind variable")
      (and (sc.comp! (sr.get Node "computation") (sc.with-width (length Variables) Env) Files Module)
           (sc.comp! (sr.get Node "body") (append B Env) Files Module)))
