\\ Proofs for a closed self/send/receive/return fragment.
(define sk.root-law?
  "reaches" Law -> (not (= (sr.get-or Law "reaches" missing) missing))
  "ensures" Law ->
    (= (sr.get-or (sr.get-or Law "ensures" [jo []]) "purity" "") "concurrent"))

(define sk.root-law-declarations?
  _ [] -> false
  Field [D | Ds] ->
    (or (and (= (sr.get-or D "kind" "") "theorem") (sk.root-law? Field D))
        (sk.root-law-declarations? Field Ds)))

(define sk.root-law-files?
  _ [] -> false
  Field [F | Fs] -> (or (sk.root-law-declarations? Field (sr.array (sr.get F "contents")))
                        (sk.root-law-files? Field Fs)))

(define sk.root-all-runs?
  [[self "$self"]
   [send "$send" [literal [pid 0]] [literal [atom Message]]]
   [receive "$receive" [equals [literal [atom Pattern]]]]
   [return [literal [atom "true"]]]] -> (= Message Pattern)
  _ -> false)

(define sk.root-law-proof
  "reaches" [single-root-replay [ja Trace]] Code ->
    (sk.require (= (cr.replay Trace (cc.start Code) "true" 64) [witness])
                "reachability replay rejected")
  "ensures" [single-root-all-runs] Code ->
    (sk.require (sk.root-all-runs? Code) "the closed root does not return true in every run")
  "ensures" [zero-timer-roundtrip] zero-timer -> true
  "reaches" [zero-timer-roundtrip] zero-timer -> true
  _ _ _ -> (simple-error "invalid closed single-root certificate"))

(define sk.root-law-guard
  missing _ [_] -> unguarded
  Helper Definition [Definition Guard] -> (sk.root-guard-value Helper Definition Guard)
  Helper Definition [Guard Definition] -> (sk.root-guard-value Helper Definition Guard)
  _ _ _ -> unsupported)

(define sk.root-guard-value
  Helper Root Definition ->
    (let Fields (sk.fields! Helper ["name" "purity"])
         Name (sr.get Helper "name")
         HelperOK (sk.require (and (sk.name? Name)
                                   (and (not (= Name (sd.get Root "name")))
                                        (= (sr.get Helper "purity") "pure")))
                              "closed root requires a pure premise")
      (if (and (sk.root-spans? Definition)
           (and (sd.tag? Definition "def" ["name" "params" "purity" "body"])
               (and (= (sd.get Definition "name") Name)
                    (and (= (sd.get Definition "purity") "pure")
                         (sd.empty? (sd.get Definition "params"))))))
        (sd.ret-atom (sd.get Definition "body"))
        unsupported)))

(define sk.root-guarded-proof
  _ [closed-root-vacuous] _ [found Atom] ->
    (sk.require (not (= Atom "true")) "closed root premise is true")
  Field Proof Code [found "true"] -> (sk.root-law-proof Field Proof Code)
  Field Proof Code unguarded -> (sk.root-law-proof Field Proof Code)
  _ _ _ _ -> (simple-error "closed root premise is false or unsupported"))

(define sk.reaches-namespace?
  ["E" "r" "l" "a" "n" "g" "." _ | _] -> true
  ["E" "l" "i" "x" "i" "r" "." _ | _] -> true
  _ -> false)

(define sk.reaches-source-module?
  Module ->
    (and (sk.name? Module)
      (and (sk.reaches-namespace? (explode Module))
        (and (not (element? Module ["Erlang.erlang" "Erlang.program"]))
             (not (sd.erlang-shadow? (reverse (explode Module))))))))

(define sk.reaches-position?
  [ji Text] -> (and (not (= Text "0")) (not (= (hd (explode Text)) "-")))
  _ -> false)

(define sk.reaches-span?
  [ja []] -> true
  [ja [Line]] -> (sk.reaches-position? Line)
  [ja [Line Column]] -> (and (sk.reaches-position? Line) (sk.reaches-position? Column))
  _ -> false)

(define sk.root-span-entries?
  [] -> true
  [[_ Value] | Rest] -> (and (sk.root-spans? Value) (sk.root-span-entries? Rest)))

(define sk.root-span-elements?
  [] -> true
  [Value | Rest] -> (and (sk.root-spans? Value) (sk.root-span-elements? Rest)))

(define sk.root-spans?
  [jo Entries] ->
    (and (sk.reaches-span? (sd.get-list "span" Entries))
         (sk.root-span-entries? Entries))
  [ja Values] -> (sk.root-span-elements? Values)
  _ -> true)

(define sk.reaches-proof-metadata!
  Proof ->
    (let Fields (sk.proof-field! Proof)
         Indent (sr.get Proof "indentation")
         Natural (sk.require (or (= Indent [ji "0"]) (sk.reaches-position? Indent))
                              "invalid reachability proof indentation")
      (sk.require (sk.reaches-span? (sr.get Proof "span"))
                  "invalid reachability proof span")))

(define sk.root-law-check
  Field Certificates [Source LawFile] ->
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
         Counts (sk.require (= (length Laws) 1) "closed root requires one theorem")
         Law (hd Laws)
         Fields (sk.fields! Law ["kind" "name" "params" "requires" Field "proof" "span"])
         Kind (sk.require (= (sr.get Law "kind") "theorem") "expected reachability theorem")
         Name (sr.get Law "name")
         NameOK (sk.require (sk.name? Name) "invalid theorem name")
         Params (sk.require (= (sr.get Law "params") [ja []]) "reachability must be closed")
         Span (sk.require (sk.reaches-span? (sr.get Law "span")) "invalid reachability theorem span")
         ProofOK (sk.reaches-proof-metadata! (sr.get Law "proof"))
         Helper (sr.get Law Field)
         HelperFields (sk.fields! Helper ["name" "purity"])
         HelperName (sr.get Helper "name")
         HelperOK (sk.require (and (sk.name? HelperName)
                                   (= (sr.get Helper "purity") "concurrent"))
                              "invalid reachability helper")
         Definition (sk.root-definition Definitions HelperName)
         Locations (sk.require (sk.root-spans? Definition) "invalid closed root source span")
         Decoded (if (sd.zero-timer-definition? Definition HelperName)
                    [ok zero-timer]
                    (sd.definition Definition HelperName))
         Guard (sk.root-law-guard (sr.get-or Law "requires" missing) Definition Definitions)
      (sk.root-law-result Field Certificates [LawModule Name 0] Decoded Guard))
   Field Certificates [Source Program LawFile] ->
     (sk.spawn-law-check Field Certificates Source Program LawFile)
   _ _ _ -> (simple-error "reachability requires exactly two files"))

(define sk.spawn-law-check
  Field Certificates Source Program LawFile ->
    (let SourceFields (sk.fields! Source ["module" "file" "imports" "contents"])
         ProgramFields (sk.fields! Program ["module" "file" "imports" "contents"])
         LawFileFields (sk.fields! LawFile ["module" "file" "imports" "contents"])
         SourceModule (sr.get Source "module")
         LawModule (sr.get LawFile "module")
         Files (sk.require
           (and (sk.reaches-source-module? SourceModule)
             (and (= (sr.get Source "imports") [ja ["Erlang.erlang"]])
               (and (= (sr.get Program "module") "Erlang.program")
                 (and (= (sr.get Program "imports") [ja [SourceModule]])
                   (and (= LawModule (cn SourceModule ".laws"))
                        (= (sr.get LawFile "imports") [ja [SourceModule "Erlang.program"]]))))))
           "invalid spawn law files or imports")
         Paths (sk.require (and (string? (sr.get Source "file"))
                             (and (string? (sr.get Program "file"))
                                  (string? (sr.get LawFile "file"))))
                           "invalid spawn source file path")
      (sk.spawn-law-declarations Field Certificates SourceModule LawModule
        (sr.array (sr.get Source "contents")) (sr.array (sr.get Program "contents"))
        (sr.array (sr.get LawFile "contents")))))

(define sk.spawn-law-declarations
  Field Certificates SourceModule LawModule Definitions [Table] [Law] ->
    (let LawFields (sk.fields! Law ["kind" "name" "params" "requires" Field "proof" "span" "table"])
         Name (sr.get Law "name")
         Helper (sr.get Law Field)
         HelperFields (sk.fields! Helper ["name" "purity"])
         HelperName (sr.get Helper "name")
         Closed (sk.require
           (and (= (sr.get Law "kind") "theorem")
             (and (sk.name? Name) (and (sk.name? HelperName)
               (and (= (sr.get Law "params") [ja []])
                 (and (= (sr.get Helper "purity") "concurrent")
                      (= (sr.get Law "table") "Erlang.program.fun_table"))))))
           "invalid closed spawn theorem")
         Span (sk.require (sk.reaches-span? (sr.get Law "span")) "invalid spawn theorem span")
         Proof (sk.reaches-proof-metadata! (sr.get Law "proof"))
         Locations (sk.require
           (sk.root-span-elements? Definitions)
           "invalid spawn source span")
         Guarded (sk.spawn-guard (sr.get-or Law "requires" missing) HelperName Definitions)
      (sk.spawn-law-program Field Certificates SourceModule LawModule Name HelperName Table Guarded))
  _ _ _ _ _ _ _ -> (simple-error "expected a single spawn theorem and its dispatcher table"))

(define sk.spawn-guard
  missing _ Definitions -> [unguarded Definitions]
  Helper Name Definitions ->
    (let Fields (sk.fields! Helper ["name" "purity"])
         GuardName (sr.get Helper "name")
         Guard (sk.root-definition Definitions GuardName)
         Root (sk.root-definition Definitions Name)
      [(sk.root-guard-value Helper Root Guard) (sk.without-definition Guard Definitions)]))

(define sk.without-definition
  _ [] -> []
  Definition [Definition | Rest] -> Rest
  Definition [Other | Rest] -> [Other | (sk.without-definition Definition Rest)])

(define sk.spawn-law-program
  Field Certificates SourceModule LawModule Name HelperName Table [Guard Definitions] ->
    (let Match (sk.require (sp.spawn-send? SourceModule HelperName Definitions Table)
                           "unsupported spawn/send program")
         Message (sd.atom (sp.message-pattern (sp.find-definition HelperName Definitions)))
      (sk.spawn-guarded-result Field Certificates LawModule Name Message Guard)))

(define sk.spawn-guarded-result
  _ [[Module Name 0 [closed-root-vacuous]]] Module Name _ [found Atom] ->
    (if (= Atom "true") (simple-error "closed spawn premise is true") [verified [[Module Name 0]]])
  Field Certificates Module Name Message unguarded ->
    (sk.spawn-law-result Field Certificates Module Name Message)
  Field Certificates Module Name Message [found "true"] ->
    (sk.spawn-law-result Field Certificates Module Name Message)
  _ _ _ _ _ _ -> (simple-error "closed spawn premise is false or unsupported"))

(define sk.spawn-law-result
  "ensures" [[Module Name 0 [spawn-send-all-runs]]] Module Name _ -> [verified [[Module Name 0]]]
  \\ The portable six-event trace checked in SpawnWitnessBinding. The
  \\ generated runner takes two internal steps before the first choice.
  "reaches" [[Module Name 0 [spawn-send-replay
     [[0 spawn] [0 send] [0 handle] [0 receive] [0 parent-exit] [0 child-exit]]]]]
    Module Name [found "hello"] -> [verified [[Module Name 0]]]
  _ _ _ _ _ -> (simple-error "invalid closed spawn certificate"))

(define sk.root-definition
  [] _ -> missing
  [Definition | More] Name ->
    (if (= (sd.get Definition "name") Name) Definition (sk.root-definition More Name)))

(define sk.root-law-result
  Field [[Module Name 0 Proof]] [Module Name 0] [ok Code] Guard ->
    (let Checked (sk.root-guarded-proof Field Proof Code Guard) [verified [[Module Name 0]]])
  _ _ _ _ _ -> (simple-error "invalid reachability certificate key or source"))

(define sk.deadlock-reject
  [lowered State [] [deadlock State []]] ->
    (simple-error "deadlock: infinite receive in the initial configuration has no enabled transition")
  _ -> (simple-error "deadlock lowering did not establish an initial stuck receive"))

(define sk.closed-root-law
  Field Request Certificates ->
    (let Witness (sd.deadlock-witness Request)
      (if (= Witness unsupported)
        (sk.closed-root-dispatch Field Request Certificates)
        (sk.deadlock-reject Witness))))

(define sk.closed-root-dispatch
  Field Request Certificates ->
    (let JSON (sr.json! Request)
         Fields (sr.fields! Request ["version" "files" "command" "options" "debug_dir"])
         Version (sk.require (= (sr.get Request "version") "1.0") "unsupported leanJ version")
         Command (sk.require (= (sr.get-or Request "command" "verify") "verify") "unsupported Lynx backend command")
         Options (sk.require (= (sr.get-or Request "options" [jo []]) [jo []]) "Shen backend options are not implemented")
         Debug (sk.require (string? (sr.get-or Request "debug_dir" "")) "debug_dir must be a string")
       (sk.root-law-check Field Certificates (sr.files Request))))
