\\ Closed single-root reachability: the proof contains only a portable trace.
(define sk.reaches-declarations?
  [] -> false
  [D | Ds] ->
    (or (and (= (sr.get-or D "kind" "") "theorem")
             (not (= (sr.get-or D "reaches" missing) missing)))
        (sk.reaches-declarations? Ds)))

(define sk.reaches-files?
  [] -> false
  [F | Fs] -> (or (sk.reaches-declarations? (sr.array (sr.get F "contents")))
                  (sk.reaches-files? Fs)))

(define sk.reaches-request?
  Request -> (sk.reaches-files? (sr.files Request)))

(define sk.reaches-proof
  [single-root-replay [ja Trace]] Code ->
    (sk.require (= (cr.replay Trace (cc.start Code) "true" 64) [witness])
                "reachability replay rejected")
  _ _ -> (simple-error "invalid single-root-replay certificate"))

(define sk.reaches-namespace?
  ["E" "r" "l" "a" "n" "g" "." _ | _] -> true
  ["E" "l" "i" "x" "i" "r" "." _ | _] -> true
  _ -> false)

(define sk.reaches-source-module?
  Module ->
    (and (sk.name? Module)
      (and (sk.reaches-namespace? (explode Module))
        (not (element? Module ["Erlang.erlang" "Erlang.program"])))))

(define sk.reaches-position?
  [ji Text] -> (and (not (= Text "0")) (not (= (hd (explode Text)) "-")))
  _ -> false)

(define sk.reaches-span?
  [ja []] -> true
  [ja [Line]] -> (sk.reaches-position? Line)
  [ja [Line Column]] -> (and (sk.reaches-position? Line) (sk.reaches-position? Column))
  _ -> false)

(define sk.reaches-proof-metadata!
  Proof ->
    (let Fields (sk.proof-field! Proof)
         Indent (sr.get Proof "indentation")
         Natural (sk.require (or (= Indent [ji "0"]) (sk.reaches-position? Indent))
                              "invalid reachability proof indentation")
      (sk.require (sk.reaches-span? (sr.get Proof "span"))
                  "invalid reachability proof span")))

(define sk.reaches-check
  Certificates [Source LawFile] ->
    (let SourceFields (sk.fields! Source ["file" "module" "imports" "contents"])
         LawFields (sk.fields! LawFile ["file" "module" "imports" "contents"])
         SourceModule (sr.get Source "module")
         LawModule (sr.get LawFile "module")
          SourceOK (sk.require (and (sk.reaches-source-module? SourceModule)
                                  (and (string? (sr.get Source "file"))
                                       (= (sr.get Source "imports") [ja ["Erlang.erlang"]])))
                              "invalid reachability source metadata")
         LawOK (sk.require (and (= LawModule (cn SourceModule ".laws"))
                               (and (string? (sr.get LawFile "file"))
                                    (= (sr.get LawFile "imports") [ja [SourceModule]])))
                           "invalid reachability law metadata")
         Definitions (sr.array (sr.get Source "contents"))
         Laws (sr.array (sr.get LawFile "contents"))
         Counts (sk.require (and (= (length Definitions) 1) (= (length Laws) 1))
                            "reachability requires one definition and one theorem")
         Definition (hd Definitions)
         Law (hd Laws)
         Fields (sk.fields! Law ["kind" "name" "params" "reaches" "proof" "span"])
         Kind (sk.require (= (sr.get Law "kind") "theorem") "expected reachability theorem")
         Name (sr.get Law "name")
         NameOK (sk.require (sk.name? Name) "invalid theorem name")
         Params (sk.require (= (sr.get Law "params") [ja []]) "reachability must be closed")
         Span (sk.require (sk.reaches-span? (sr.get Law "span")) "invalid reachability theorem span")
         ProofOK (sk.reaches-proof-metadata! (sr.get Law "proof"))
         Helper (sr.get Law "reaches")
         HelperFields (sk.fields! Helper ["name" "purity"])
         HelperName (sr.get Helper "name")
         HelperOK (sk.require (and (sk.name? HelperName)
                                   (= (sr.get Helper "purity") "concurrent"))
                              "invalid reachability helper")
         Decoded (sd.definition Definition HelperName)
      (sk.reaches-result Certificates [LawModule Name 0] Decoded))
   _ _ -> (simple-error "reachability requires exactly two files"))

(define sk.reaches-result
  [[Module Name 0 Proof]] [Module Name 0] [ok Code] ->
    (let Checked (sk.reaches-proof Proof Code) [verified [[Module Name 0]]])
  _ _ _ -> (simple-error "invalid reachability certificate key or source"))

(define sk.closed-reaches
  Request Certificates ->
    (let JSON (sr.json! Request)
         Fields (sr.fields! Request ["version" "files" "command" "options" "debug_dir"])
         Version (sk.require (= (sr.get Request "version") "1.0") "unsupported leanJ version")
         Command (sk.require (= (sr.get-or Request "command" "verify") "verify") "unsupported Lynx backend command")
         Options (sk.require (= (sr.get-or Request "options" [jo []]) [jo []]) "Shen backend options are not implemented")
         Debug (sk.require (string? (sr.get-or Request "debug_dir" "")) "debug_dir must be a string")
       (sk.reaches-check Certificates (sr.files Request))))
