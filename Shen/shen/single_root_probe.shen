\\ Experimental exact counterpart of Lean's SingleRootJson.decode.
\\ It consumes the already-decoded [jo ...]/[ja ...] transport, never grants
\\ certificate acceptance, and is not a proved implementation refinement.

(define sd.entries
  [jo Entries] -> Entries
  _ -> invalid)
(define sd.get-list
  Key [[Key Value] | _] -> Value
  Key [_ | More] -> (sd.get-list Key More)
  _ _ -> missing)
(define sd.get
  Object Key -> (sd.get-list Key (sd.entries Object)))
(define sd.keys-ok
  [] _ _ -> true
  [[Key _] | More] Allowed Seen ->
    (and (string? Key)
      (and (element? Key Allowed)
        (and (not (element? Key Seen)) (sd.keys-ok More Allowed [Key | Seen]))))
  _ _ _ -> false)
(define sd.fields?
  [jo Entries] Allowed -> (sd.keys-ok Entries Allowed [])
  _ _ -> false)
(define sd.tag?
  Object Kind Allowed ->
    (and (sd.fields? Object ["kind" "span" | Allowed]) (= (sd.get Object "kind") Kind)))
(define sd.single
  [ja [Value]] -> Value
  _ -> missing)
(define sd.empty?
  [ja []] -> true
  _ -> false)
(define sd.atom
  Object ->
    (if (and (sd.tag? Object "atom" ["value"]) (string? (sd.get Object "value")))
      [found (sd.get Object "value")] invalid))
(define sd.digits?
  "" -> true
  Text -> (let C (string->n (pos Text 0))
    (and (and (>= C 48) (<= C 57)) (sd.digits? (tlstr Text)))))
(define sd.var
  Object -> (sd.var-name (sd.tag? Object "var" ["name"]) (sd.get Object "name")))
(define sd.var-name
  true [ji Text] ->
    (if (and (string? Text) (and (not (= Text "")) (sd.digits? Text))) [found Text] invalid)
  _ _ -> invalid)
(define sd.ret-atom
  Object ->
    (if (sd.tag? Object "return" ["values"])
      (sd.atom (sd.single (sd.get Object "values"))) invalid))
(define sd.remote?
  Object Name Purity ->
    (and (sd.tag? Object "remote_call" ["module" "name" "purity" "args"])
      (and (= (sd.get Object "module") "Erlang.erlang")
        (and (= (sd.get Object "name") Name) (= (sd.get Object "purity") Purity)))))
(define sd.decode
  Request Module Function ->
    (if (and (string? Module) (string? Function))
      (sd.file Request Module Function) unsupported))
(define sd.file
  Request Module Function ->
    (if (and (sd.fields? Request ["version" "files"]) (= (sd.get Request "version") "1.0"))
      (sd.file1 (sd.single (sd.get Request "files")) Module Function) unsupported))
(define sd.file1
  File Module Function ->
    (if (and (sd.fields? File ["module" "file" "imports" "contents"])
         (and (= (sd.get File "module") Module)
           (and (string? (sd.get File "file"))
                (= (sd.get File "imports") [ja ["Erlang.erlang"]]))))
      (sd.definition (sd.single (sd.get File "contents")) Function) unsupported))
(define sd.definition
  Def Function ->
    (if (and (sd.tag? Def "def" ["name" "params" "purity" "body"])
         (and (= (sd.get Def "name") Function)
           (and (= (sd.get Def "purity") "concurrent") (sd.empty? (sd.get Def "params")))))
      (sd.bind-self (sd.get Def "body")) unsupported))
(define sd.bind-self
  Body ->
    (if (sd.tag? Body "bind" ["vars" "computation" "body"])
      (sd.self-checked (sd.var (sd.single (sd.get Body "vars")))
        (sd.get Body "computation") (sd.get Body "body")) unsupported))
(define sd.self-checked
  [found Binder] Self Body ->
    (if (and (sd.remote? Self "self" "sequential") (sd.empty? (sd.get Self "args")))
      (sd.bind-send Binder Body) unsupported)
  _ _ _ -> unsupported)
(define sd.bind-send
  Binder Body ->
    (if (and (sd.tag? Body "bind" ["vars" "computation" "body"])
             (sd.tag? (sd.single (sd.get Body "vars")) "wildcard" []))
      (sd.send-checked Binder (sd.get Body "computation") (sd.get Body "body")) unsupported))
(define sd.send-checked
  Binder Send Body ->
    (if (sd.remote? Send "send" "concurrent")
      (sd.send-args Binder (sd.get Send "args") Body) unsupported))
(define sd.send-args
  Binder [ja [Target Payload]] Body -> (sd.send-values Binder (sd.var Target) (sd.atom Payload) Body)
  _ _ _ -> unsupported)
(define sd.send-values
  Binder [found Binder] [found Message] Body -> (sd.receive Message Body)
  _ _ _ _ -> unsupported)
(define sd.receive
  Message Node ->
    (if (and (sd.tag? Node "receive" ["timeout" "message" "cases" "after"])
          (and (= (sd.atom (sd.get Node "timeout")) [found "infinity"])
               (sd.found? (sd.var (sd.get Node "message")))))
      (sd.clause Message (sd.single (sd.get Node "cases")) (sd.get Node "after")) unsupported))
(define sd.found?
  [found _] -> true
  _ -> false)
(define sd.clause
  Message Clause After ->
    (if (and (sd.fields? Clause ["span" "vars" "pattern" "guard" "body"])
          (and (sd.empty? (sd.get Clause "vars"))
            (and (= (sd.ret-atom (sd.get Clause "guard")) [found "true"])
                 (= (sd.ret-atom After) [found "true"]))))
      (sd.lower Message (sd.atom (sd.get Clause "pattern")) (sd.ret-atom (sd.get Clause "body"))) unsupported))
(define sd.lower
  Message [found Pattern] [found Result] ->
    [ok [[self "$self"] [send "$send" [literal [pid 0]] [literal [atom Message]]]
      [receive "$receive" [equals [literal [atom Pattern]]]] [return [literal [atom Result]]]]]
  _ _ _ -> unsupported)

\\ Diagnostic summaries do not constitute or request theorem acceptance.
(define sd.report
  [ok Code] Fuel -> [ok Code (cc.summarize (cc.explore (cc.start Code) Fuel))]
  unsupported _ -> unsupported)
(define sd.batch
  [] _ -> []
  [Request | More] Fuel ->
    [(sd.report (sd.decode Request "Erlang.lynx_self_roundtrip" "run") Fuel) |
      (sd.batch More Fuel)]
  _ _ -> [unsupported])
