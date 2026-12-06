\\ Portable inert-data runner. The only executable code is the fixed checker.
\\ Both paths arrive as UTF-8 byte lists; program strings use lj.decode-json.

(define sd.slurp
  Stream Acc ->
    (let Byte (read-byte Stream)
      (if (= Byte -1) (reverse Acc) (sd.slurp Stream [Byte | Acc]))))

(define sd.string
  [] -> ""
  [Code | More] -> (cn (n->string Code) (sd.string More)))

(define sd.one
  [Only] -> Only
  _ -> (simple-error "expected exactly one inert data form"))

(define sd.read
  Path -> (sd.one (read-from-string-unprocessed (read-file-as-string Path))))

(define sd.certificate
  Source -> (sd.one (read-from-string-unprocessed Source)) where (string? Source)
  Data -> Data)

(define sd.certificates
  [] -> []
  [[Module Name Arity Certificate] | More] ->
    [[Module Name Arity (sd.certificate Certificate)] | (sd.certificates More)]
  _ -> (simple-error "malformed certificate table"))

(define sd.json-chars
  "" -> ""
  Text ->
    (let Char (pos Text 0) Code (string->n Char)
      (cn (if (= Code 34) (cn (n->string 92) (n->string 34))
            (if (= Code 92) (cn (n->string 92) (n->string 92))
              (if (= Code 10) (cn (n->string 92) "n")
                (if (= Code 13) (cn (n->string 92) "r")
                  (if (= Code 9) (cn (n->string 92) "t")
                    (if (< Code 32) "?" Char))))))
          (sd.json-chars (tlstr Text)))))

(define sd.json-string
  Text -> (cn (n->string 34) (cn (sd.json-chars Text) (n->string 34))))

(define sd.json-laws
  [] -> ""
  [[Module Name Arity]] ->
    (cn "{" (cn (sd.json-string "module")
      (cn ":" (cn (sd.json-string Module)
        (cn "," (cn (sd.json-string "name")
          (cn ":" (cn (sd.json-string Name)
            (cn "," (cn (sd.json-string "arity")
              (cn ":" (cn (str Arity) "}"))))))))))))
  [Law | More] -> (cn (sd.json-laws [Law]) (cn "," (sd.json-laws More))))

(define sd.verdict
  [verified Laws] ->
    (cn "{" (cn (sd.json-string "status")
      (cn ":" (cn (sd.json-string "verified")
        (cn "," (cn (sd.json-string "laws")
          (cn ":[" (cn (sd.json-laws Laws) "]}"))))))))
  _ -> (simple-error "proof kernel returned no verified verdict"))

(define sd.run
  [request ProgramPath CertificatesPath] ->
    (sd.verdict
      (sk.verify (lj.decode-json (sd.read (sd.string ProgramPath)))
                 (sd.certificates
                   (lj.decode-json (sd.read (sd.string CertificatesPath))))))
  _ -> (simple-error "expected program and certificate paths"))

(define sd.rejection
  Error ->
    (cn "{" (cn (sd.json-string "status")
      (cn ":" (cn (sd.json-string "rejected")
        (cn "," (cn (sd.json-string "error")
          (cn ":" (cn (sd.json-string (error-to-string Error)) "}")))))))))

(define sd.main
  -> (let Enabled (set *hush* false)
          Explain (if (bound? *lynx-explain*) (value *lynx-explain*) (set *lynx-explain* false))
          Log (if (bound? *lynx-explain-log*) true (set *lynx-explain-log* []))
          Verdict
            (trap-error
              (sd.run (sd.one (read-from-string-unprocessed
                        (sd.string (sd.slurp (stinput) [])))))
              (/. Error (sd.rejection Error)))
       (do (pr (cn Verdict (n->string 10)) (stoutput))
           (set *hush* true))))
