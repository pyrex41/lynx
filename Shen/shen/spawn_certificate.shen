\\ Fixed-shape checker for the captured spawn/send all-runs certificate.
\\ The caller validates the three-file and law envelope.

(define sp.spawn-send?
  SourceModule HelperName Definitions Table ->
    (and (= (length Definitions) 2)
      (and (sp.beam-module? (explode SourceModule))
        (let Run (sp.find-definition HelperName Definitions)
          (let Child (sp.other-definition HelperName Definitions)
            (and (not (= Run missing))
              (and (not (= Child missing))
                (and (not (= (sd.get Run "name") (sd.get Child "name")))
                  (and (sp.run? Run)
                    (and (sp.child? Child (sp.message-pattern Run))
                      (and (sp.dispatch? Table (sp.beam-module (explode SourceModule)) Child)
                        (sp.closure-matches? Run (sp.beam-module (explode SourceModule)) Child))))))))))))
(define sp.beam-module?
  ["E" "r" "l" "a" "n" "g" "." | [_ | _]] -> true
  _ -> false)

(define sp.beam-module
  ["E" "r" "l" "a" "n" "g" "." | More] -> (sk.concat-chars More)
  _ -> "")

(define sp.find-definition
  Name [First Second] ->
    (if (= (sd.get First "name") Name)
      (if (= (sd.get Second "name") Name) missing First)
      (if (= (sd.get Second "name") Name) Second missing))
  _ _ -> missing)

(define sp.other-definition
  Name [First Second] ->
    (if (= (sd.get First "name") Name)
      (if (= (sd.get Second "name") Name) missing Second)
      (if (= (sd.get Second "name") Name) First missing))
  _ _ -> missing)

(define sp.run?
  Run ->
    (and (sd.tag? Run "def" ["name" "params" "purity" "body"])
      (and (= (sd.get Run "purity") "concurrent")
        (and (sd.empty? (sd.get Run "params"))
          (let SelfBind (sd.get Run "body")
            (and (sd.tag? SelfBind "bind" ["vars" "computation" "body"])
              (and (sp.one-var? (sd.get SelfBind "vars"))
                (and (sp.exact-call? (sd.get SelfBind "computation") "self" [] "sequential")
                  (sp.closure-bind? (sd.get SelfBind "body")
                                    (sd.single (sd.get SelfBind "vars"))))))))))
  _ -> false)

(define sp.closure-bind?
  Bind Parent ->
    (and (sd.tag? Bind "bind" ["vars" "computation" "body"])
      (and (sp.one-var? (sd.get Bind "vars"))
        (let ClosureVar (sd.single (sd.get Bind "vars"))
          (and (sp.var? ClosureVar)
            (and (not (sp.same-var? Parent ClosureVar))
              (sp.spawn-bind? (sd.get Bind "body") Parent ClosureVar
                              (sd.get Bind "computation")))))))
  _ _ -> false)

(define sp.spawn-bind?
  Bind Parent ClosureVar ClosureReturn ->
    (and (sd.tag? Bind "bind" ["vars" "computation" "body"])
      (and (sp.one-wildcard? (sd.get Bind "vars"))
        (and (sp.spawn-call? (sd.get Bind "computation") ClosureVar)
          (and (sp.closure? ClosureReturn Parent)
            (sp.receive? (sd.get Bind "body"))))))
  _ _ _ _ -> false)

(define sp.closure?
  Return Parent ->
    (and (sd.tag? Return "return" ["values"])
      (let Values (sd.get Return "values")
        (and (= (length (sr.array Values)) 1)
          (let Closure (sd.single Values)
            (and (sd.tag? Closure "function" ["module" "name" "arity" "external" "captures"])
              (and (= (sd.get Closure "arity") [ji "0"])
                (and (= (sd.get Closure "external") jfalse)
                  (and (= (length (sr.array (sd.get Closure "captures"))) 1)
                    (sp.same-var? Parent (sd.single (sd.get Closure "captures")))))))))))
  _ _ -> false)
(define sp.closure-matches?
  Run Beam Child ->
    (let SelfBind (sd.get Run "body")
      (let ClosureBind (sd.get SelfBind "body")
        (let Return (sd.get ClosureBind "computation")
          (let Closure (sd.single (sd.get Return "values"))
            (and (= (sd.get Closure "module") Beam)
              (= (sd.get Closure "name") (sd.get Child "name")))))))
  _ _ _ -> false)

(define sp.spawn-call?
  Ast ClosureVar ->
    (and (sp.exact-call? Ast "spawn" [ClosureVar] "concurrent")
      (and (sp.exact-fields? Ast ["args" "kind" "module" "name" "purity" "span"])
        (and (= (length (sr.array (sd.get Ast "args"))) 1)
          (sp.same-var? ClosureVar (sd.single (sd.get Ast "args"))))))
  _ _ -> false)

(define sp.receive?
  Ast ->
    (and (sd.tag? Ast "receive" ["timeout" "message" "cases" "after"])
      (and (= (sd.atom (sd.get Ast "timeout")) [found "infinity"])
        (and (sp.var? (sd.get Ast "message"))
          (let Cases (sr.array (sd.get Ast "cases"))
            (and (= (length Cases) 1)
              (let Case (hd Cases)
                (and (sr.fields! Case ["span" "vars" "pattern" "guard" "body"])
                  (and (sd.empty? (sd.get Case "vars"))
                    (and (sp.return-true? (sd.get Case "guard"))
                      (and (sp.return-true? (sd.get Case "body"))
                        (sp.return-true? (sd.get Ast "after"))))))))))))
  _ -> false)

(define sp.message-pattern
  Run ->
    (let SelfBind (sd.get Run "body")
      (let ClosureBind (sd.get SelfBind "body")
        (let SpawnBind (sd.get ClosureBind "body")
          (let Receive (sd.get SpawnBind "body")
            (let Case (sd.single (sd.get Receive "cases"))
              (sd.get Case "pattern"))))))
  _ -> missing)

(define sp.return-true?
  Ast ->
    (and (sd.tag? Ast "return" ["values"])
      (let Values (sr.array (sd.get Ast "values"))
        (and (= (length Values) 1)
          (and (sd.tag? (hd Values) "atom" ["value"])
            (= (sd.get (hd Values) "value") "true")))))
  _ -> false)

(define sp.child?
  Child Pattern ->
    (and (sd.tag? Child "def" ["name" "params" "purity" "body"])
      (and (= (sd.get Child "purity") "concurrent")
        (and (sp.one-var? (sd.get Child "params"))
          (let Body (sd.get Child "body")
            (and (sd.remote? Body "send" "concurrent")
              (and (sp.exact-fields? Body ["args" "kind" "module" "name" "purity" "span"])
                (let Args (sr.array (sd.get Body "args"))
                  (and (= (length Args) 2)
                    (and (sp.same-var? (hd (sr.array (sd.get Child "params"))) (hd Args))
                      (sp.same-atom? Pattern (hd (tl Args))))))))))))
  _ _ -> false)

(define sp.dispatch?
  Table Beam Child ->
    (and (sd.tag? Table "fun_table" ["name" "entries"])
      (and (= (sd.get Table "name") "fun_table")
        (and (sp.exact-fields? Table ["entries" "kind" "name" "span"])
          (let Entries (sr.array (sd.get Table "entries"))
            (and (= (length Entries) 1)
              (sp.dispatch-entry? (hd Entries) Beam Child)))))))

(define sp.dispatch-entry?
  Entry Beam Child ->
    (and (sp.exact-fields? Entry ["args" "body" "captures" "module" "name" "purity" "span"])
      (and (= (sd.get Entry "module") Beam)
        (and (= (sd.get Entry "name") (sd.get Child "name"))
          (and (= (sd.get Entry "purity") "concurrent")
            (and (sd.empty? (sd.get Entry "args"))
              (and (= (length (sr.array (sd.get Entry "captures"))) 1)
                (sp.dispatch-call? (sd.get Entry "body")
                  (sd.single (sd.get Entry "captures")) Beam Child))))))))
(define sp.dispatch-call?
  Call Capture Beam Child ->
    (and (sd.tag? Call "remote_call" ["module" "name" "purity" "args"])
      (and (= (sd.get Call "module") (sp.erlang-module Beam))
        (and (= (sd.get Call "name") (sd.get Child "name"))
          (and (= (sd.get Call "purity") "concurrent")
            (let Args (sr.array (sd.get Call "args"))
              (and (= (length Args) 1)
                (sp.same-var? Capture (hd Args))))))))
  _ _ _ _ -> false)

(define sp.erlang-module
  Beam -> (sk.concat-chars ["E" "r" "l" "a" "n" "g" "." | (explode Beam)]))

(define sp.same-atom?
  Pattern Value ->
    (and (sd.tag? Pattern "atom" ["value"])
      (and (sd.tag? Value "atom" ["value"])
        (let Left (sd.atom Pattern)
          (let Right (sd.atom Value)
            (and (sp.found-atom? Left)
              (and (sp.found-atom? Right)
                (= Left Right)))))))
  _ _ -> false)

(define sp.found-atom?
  [found _] -> true
  _ -> false)

(define sp.exact-call?
  Ast Name Args Purity ->
    (and (sd.remote? Ast Name Purity)
      (and (= (sd.get Ast "module") "Erlang.erlang")
        (sp.call-args? (sr.array (sd.get Ast "args")) Args)))
  _ _ _ _ -> false)

(define sp.call-args?
  [] [] -> true
  [Actual | More] [Expected | Rest] ->
    (and (sp.same-var? Actual Expected)
      (sp.call-args? More Rest))
  _ _ -> false)

(define sp.exact-fields?
  Object Expected ->
    (let Actual (sr.keys (sr.entries Object))
      (and (= (length Actual) (length Expected))
        (and (sr.unique? Actual)
          (sp.fields-in? Actual Expected))))
  _ _ -> false)

(define sp.fields-in?
  [] _ -> true
  [Key | More] Expected ->
    (and (element? Key Expected)
      (sp.fields-in? More Expected)))

(define sp.one-var?
  Array -> (and (= (length (sr.array Array)) 1)
                (sp.var? (sd.single Array)))
  _ -> false)

(define sp.one-wildcard?
  Array -> (and (= (length (sr.array Array)) 1)
                (sd.tag? (sd.single Array) "wildcard" []))
  _ -> false)

(define sp.var?
  Ast -> (and (sd.tag? Ast "var" ["name"])
              (sp.var-id? (sr.var-id (sd.get Ast "name"))))
  _ -> false)

(define sp.var-id?
  [num _] -> true
  [str _] -> true
  [generated _] -> true
  _ -> false)

(define sp.same-var?
  Left Right ->
    (and (sp.var? Left)
      (and (sp.var? Right)
        (= (sr.var-id (sd.get Left "name"))
           (sr.var-id (sd.get Right "name")))))
  _ _ -> false)
