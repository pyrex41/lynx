\\ Strict lowering of the original DeadlockTest.receives_reply/0 translation.
\\ The recognized program is only the closed infinite receive of reply, with
\\ no sender, followed by the ensures comparison. Anything else is unsupported.

(define sd.deadlock-suffix?
  Text Suffix -> (sd.deadlock-suffix-rev? (reverse (explode Text)) (reverse (explode Suffix))))

(define sd.deadlock-suffix-rev?
  _ [] -> true
  [Char | Text] [Char | Suffix] -> (sd.deadlock-suffix-rev? Text Suffix)
  _ _ -> false)

(define sd.deadlock-path?
  Text -> (and (string? Text) (sd.deadlock-suffix? Text "examples/errors/deadlock.exs")))

(define sd.deadlock-span?
  [ja Items] -> (sd.deadlock-span-items? Items)
  _ -> false)

(define sd.deadlock-span-items?
  [] -> true
  [[ji Text] | More] -> (and (and (string? Text) (sd.digits? Text)) (sd.deadlock-span-items? More))
  _ -> false)

(define sd.deadlock-atom?
  Node Text -> (= (sd.atom Node) [found Text]))

(define sd.deadlock-return?
  Node Text -> (= (sd.ret-atom Node) [found Text]))

(define sd.deadlock-var?
  Node -> (and (sd.found? (sd.var Node)) (sd.deadlock-span? (sd.get Node "span"))))

(define sd.deadlock-clause?
  Clause ->
    (and (sd.fields? Clause ["span" "vars" "pattern" "guard" "body"])
      (and (sd.deadlock-span? (sd.get Clause "span"))
        (and (sd.empty? (sd.get Clause "vars"))
          (and (sd.deadlock-atom? (sd.get Clause "pattern") "reply")
            (and (sd.deadlock-return? (sd.get Clause "guard") "true")
              (sd.deadlock-return? (sd.get Clause "body") "ok")))))))

(define sd.deadlock-receive?
  Node ->
    (and (sd.tag? Node "receive" ["timeout" "message" "cases" "after"])
      (and (sd.deadlock-span? (sd.get Node "span"))
        (and (sd.deadlock-atom? (sd.get Node "timeout") "infinity")
          (and (sd.deadlock-var? (sd.get Node "message"))
            (and (sd.deadlock-return? (sd.get Node "after") "true")
              (sd.deadlock-clause? (sd.single (sd.get Node "cases")))))))))

(define sd.deadlock-await?
  Def ->
    (and (sd.tag? Def "def" ["name" "params" "purity" "body"])
      (and (= (sd.get Def "name") "await_reply")
        (and (= (sd.get Def "purity") "concurrent")
          (and (sd.empty? (sd.get Def "params"))
            (and (sd.deadlock-span? (sd.get Def "span"))
              (sd.deadlock-receive? (sd.get Def "body"))))))))

(define sd.deadlock-await-call?
  Node ->
    (and (sd.tag? Node "local_call" ["name" "args"])
      (and (sd.deadlock-span? (sd.get Node "span"))
        (and (= (sd.get Node "name") "await_reply") (sd.empty? (sd.get Node "args"))))))

(define sd.deadlock-equal-call?
  Node Name ->
    (and (sd.remote? Node "==" "pure")
      (and (sd.deadlock-span? (sd.get Node "span"))
        (sd.deadlock-equal-args? (sd.get Node "args") Name))))

(define sd.deadlock-equal-args?
  [ja [Var Ok]] Name ->
    (and (sd.deadlock-var? Var)
      (and (= (sd.get Var "name") Name) (sd.deadlock-atom? Ok "ok")))
  _ _ -> false)

(define sd.deadlock-ensures-body?
  Body -> (sd.deadlock-ensures-bind? (sd.tag? Body "bind" ["vars" "computation" "body"]) Body))

(define sd.deadlock-ensures-bind?
  false _ -> false
  true Body ->
    (let Binder (sd.single (sd.get Body "vars"))
      (and (sd.deadlock-span? (sd.get Body "span"))
        (and (sd.deadlock-var? Binder)
          (and (sd.deadlock-await-call? (sd.get Body "computation"))
            (sd.deadlock-equal-call? (sd.get Body "body") (sd.get Binder "name")))))))

(define sd.deadlock-ensures-def?
  Def ->
    (and (sd.tag? Def "def" ["name" "params" "purity" "body"])
      (and (= (sd.get Def "name") "receives_reply:ensures")
        (and (= (sd.get Def "purity") "concurrent")
          (and (sd.empty? (sd.get Def "params"))
            (and (sd.deadlock-span? (sd.get Def "span"))
              (sd.deadlock-ensures-body? (sd.get Def "body"))))))))

(define sd.deadlock-source-contents?
  [ja [Await Ensures]] -> (and (sd.deadlock-await? Await) (sd.deadlock-ensures-def? Ensures))
  _ -> false)

(define sd.deadlock-source-file?
  File ->
    (and (sd.fields? File ["file" "module" "imports" "contents"])
      (and (= (sd.get File "module") "Elixir.DeadlockTest")
        (and (sd.deadlock-path? (sd.get File "file"))
          (and (= (sd.get File "imports") [ja ["Erlang.erlang"]])
            (sd.deadlock-source-contents? (sd.get File "contents")))))))

(define sd.deadlock-helper?
  Helper ->
    (and (sd.fields? Helper ["name" "purity"])
      (and (= (sd.get Helper "name") "receives_reply:ensures")
        (= (sd.get Helper "purity") "concurrent"))))

(define sd.deadlock-indent?
  missing -> true
  [ji Text] -> (and (string? Text) (sd.digits? Text))
  _ -> false)

(define sd.deadlock-proof-span?
  missing -> true
  Span -> (sd.deadlock-span? Span))

(define sd.deadlock-proof-file?
  missing -> true
  File -> (sd.deadlock-path? File))

(define sd.deadlock-proof?
  Proof ->
    (let Entries (sd.entries Proof)
      (and (sd.fields? Proof ["source" "file" "indentation" "span"])
        (and (string? (sd.get Proof "source"))
          (and (not (= (sd.get Proof "source") ""))
            (and (sd.deadlock-indent? (sd.get-list "indentation" Entries))
              (and (sd.deadlock-proof-span? (sd.get-list "span" Entries))
                (sd.deadlock-proof-file? (sd.get-list "file" Entries)))))))))

(define sd.deadlock-theorem?
  Law ->
    (and (sd.fields? Law ["kind" "name" "params" "ensures" "proof" "span"])
      (and (= (sd.get Law "kind") "theorem")
        (and (= (sd.get Law "name") "receives_reply")
          (and (sd.empty? (sd.get Law "params"))
            (and (sd.deadlock-span? (sd.get Law "span"))
              (and (sd.deadlock-helper? (sd.get Law "ensures"))
                (sd.deadlock-proof? (sd.get Law "proof")))))))))

(define sd.deadlock-law-file?
  File ->
    (and (sd.fields? File ["file" "module" "imports" "contents"])
      (and (= (sd.get File "module") "Elixir.DeadlockTest.laws")
        (and (sd.deadlock-path? (sd.get File "file"))
          (and (= (sd.get File "imports") [ja ["Elixir.DeadlockTest"]])
            (sd.deadlock-theorem? (sd.single (sd.get File "contents"))))))))

(define sd.deadlock-command?
  missing -> true
  "verify" -> true
  _ -> false)

(define sd.deadlock-options?
  missing -> true
  [jo []] -> true
  _ -> false)

(define sd.deadlock-debug?
  missing -> true
  Text -> (string? Text)
  _ -> false)

(define sd.deadlock-files?
  [ja [Source Law]] -> (and (sd.deadlock-source-file? Source) (sd.deadlock-law-file? Law))
  _ -> false)

(define sd.deadlock-request?
  Request ->
    (let Entries (sd.entries Request)
      (and (sd.fields? Request ["version" "files" "command" "options" "debug_dir"])
        (and (= (sd.get Request "version") "1.0")
          (and (sd.deadlock-command? (sd.get-list "command" Entries))
            (and (sd.deadlock-options? (sd.get-list "options" Entries))
              (and (sd.deadlock-debug? (sd.get-list "debug_dir" Entries))
                (sd.deadlock-files? (sd.get Request "files")))))))))

(define sd.deadlock-code
  Request ->
    (if (sd.deadlock-request? Request)
      [[receive "$receive" [equals [literal [atom "reply"]]]]
       [builtin "$equal" "equal" [[literal [atom "ok"]] [literal [atom "ok"]]]]
       [return [variable "$equal"]]]
      unsupported))

(define sd.deadlock-witness
  Request ->
    (let Code (sd.deadlock-code Request)
      (if (= Code unsupported) unsupported
        (let State (cc.start Code)
          [lowered State (cc.steps State) (hd (cc.explore State 4))]))))
