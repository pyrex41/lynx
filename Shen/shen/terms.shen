\\ Tuple and map support for the conservative Lynx term runtime.

(define st.value-kind!
  "float" Node _ ->
    (let Fields (sr.fields! Node ["kind" "negative" "exponent" "fraction" "span"])
         Sign (sr.require (element? (sr.get Node "negative") [jtrue jfalse])
                          "float negative flag must be boolean")
         Exponent (sr.integer (sr.get Node "exponent"))
         Fraction (sr.integer (sr.get Node "fraction"))
      (and (st.float-field! Exponent "2047" "float exponent must fit the finite binary64 range")
           (st.float-field! Fraction "4503599627370496" "float fraction must fit 52 bits")))
  "bitstring" Node _ ->
    (let Fields (sr.fields! Node ["kind" "bytes" "last_bits" "pooled" "span"])
         Bytes (sr.array (sr.get Node "bytes"))
         LastBits (sr.integer (sr.get Node "last_bits"))
      (and (st.bitstring-bytes! Bytes)
        (let Count (sn.compare-int LastBits "7")
          (sr.require (and (not (= (sn.compare-int LastBits "0") lt))
                           (not (= Count gt))) "bitstring last_bits must be between 0 and 7")
          (sr.require (or (not (= (length Bytes) 0)) (= LastBits "0"))
                      "empty bitstring must have zero last_bits")
          (sr.require (st.bitstring-padding? Bytes LastBits)
                      "bitstring padding bits must be zero"))))
  "function" Node Env ->
    (let Fields (sr.fields! Node ["kind" "external" "module" "name" "arity" "captures" "span"])
         External (sr.require (element? (sr.get Node "external") [jtrue jfalse])
                              "function external flag must be boolean")
         Module (sr.require (string? (sr.get Node "module")) "function module must be a string")
         Name (sr.require (string? (sr.get Node "name")) "function name must be a string")
         Arity (sr.integer (sr.get Node "arity"))
         ArityOK (sr.require (sr.digits? Arity)
                             "function arity must be a nonnegative integer")
      (sr.values! (sr.array (sr.get Node "captures")) Env))
  "tuple" Node Env ->
    (let Fields (sr.fields! Node ["kind" "elements" "pooled" "span"])
         Items (sr.array (sr.get Node "elements"))
      (sr.values! Items Env))
  "map" Node Env ->
    (let Fields (sr.fields! Node ["kind" "entries" "pooled" "span"])
         Pairs (sr.array (sr.get Node "entries"))
      (st.json-pairs! Pairs Env))
  "var" Node Env -> (sr.value-kind! "var" Node Env)
  "integer" Node Env -> (sr.value-kind! "integer" Node Env)
  "atom" Node Env -> (sr.value-kind! "atom" Node Env)
  "nil" Node Env -> (sr.value-kind! "nil" Node Env)
  "cons" Node Env -> (sr.value-kind! "cons" Node Env)
  _ _ _ -> (sr.fail "unsupported leanJ value node"))

\\ Keep the wire representation canonical and small enough to inspect exactly.
(define st.bitstring-byte!
  Node ->
    (let Byte (sr.integer Node)
      (sr.require (and (not (= (sn.compare-int Byte "0") lt))
                       (not (= (sn.compare-int Byte "255") gt)))
                  "bitstring bytes must be between 0 and 255")))
(define st.bitstring-bytes!
  [] -> true
  [Byte | More] -> (and (st.bitstring-byte! Byte) (st.bitstring-bytes! More))
  _ -> (sr.fail "bitstring bytes must be an array"))
(define st.bitstring-bytes
  [] -> []
  [Byte | More] -> [(sr.integer Byte) | (st.bitstring-bytes More)])
(define st.pow2
  0 -> 1
  N -> (* 2 (st.pow2 (- N 1))))
(define st.last
  [Only] -> Only
  [_ | More] -> (st.last More))
(define st.bitstring-padding?
  _ "0" -> true
  [] _ -> true
  Bytes LastBits ->
    (let Last (sr.integer (st.last Bytes))
         Bits (sn.small-from-mag LastBits)
         Unused (- 8 Bits)
         Pair (sn.div-mag (sn.mag Last) (sn.small-decimal (st.pow2 Unused)))
      (= (hd (tl Pair)) "0")))

(define st.bitstring-size
  Bytes "0" -> (sn.small-decimal (* (length Bytes) 8))
  Bytes LastBits ->
    (if (= (length Bytes) 0) "0"
      (sn.small-decimal (+ (* (- (length Bytes) 1) 8) (sn.small-from-mag LastBits)))))

(define st.segment-width
  Size Unit -> (sn.multiply-mag Size (sn.small-decimal Unit)))
(define st.pow2-decimal
  Width -> (st.pow2-decimal-loop "1" Width))
(define st.pow2-decimal-loop
  Value 0 -> Value
  Value Width -> (st.pow2-decimal-loop (sn.double-mag Value) (- Width 1)))

\\ Table rows in the supported fragment are direct remote calls to source
\\ functions. Nested dispatch in a selected callback is checked separately.
(define st.source-module
  Module -> (cn "Erlang." Module))

(define st.fun-entry!
  Entry Files ->
    (let Fields (sr.fields! Entry ["module" "name" "captures" "args" "body" "purity" "dispatches" "span"])
         Module (sr.get Entry "module")
         Name (sr.get Entry "name")
         NamesOK (sr.require (sr.names? [Module Name]) "invalid function table identity")
         EntryPurity (sr.get Entry "purity")
         PurityOK (sr.require (element? EntryPurity ["pure" "sequential"])
                               "only pure and sequential function table entries are supported")
         Dispatches (sr.get-or Entry "dispatches" jfalse)
         DispatchOK (sr.require (element? Dispatches [jtrue jfalse])
                                 "function table dispatch marker must be boolean")
         Captures (sr.binders (sr.array (sr.get Entry "captures")))
         Args (sr.binders (sr.array (sr.get Entry "args")))
         Binders (append Captures Args)
         Unique (sr.require (sr.unique? Binders) "duplicate function table binder")
         Body (sr.get Entry "body")
         Remote (sr.require (and (= (sr.get Body "kind") "remote_call")
                                 (= (sr.get Body "purity") EntryPurity))
                            "function table body must be a direct call of the same purity")
         Checked (sr.comp! Body Binders Files (st.source-module Module))
      [[Module Name (length Args)]]))

\\ Check the actual call closure of a pure callback. Definition purity and
\\ dispatch markers are checked against every reached source definition; cycles
\\ terminate by identity (module/name/arity). Closed runs can check selected
\\ dynamic targets when invoked; quantified callback proofs cannot use this.
(define st.pure-callback-target!
  Body Files Nested ->
    (let Module (sr.get Body "module")
         Name (sr.get Body "name")
         Args (sr.array (sr.get Body "args"))
         Source (sr.require (and (not (sr.runtime-builtin? Module Name (length Args)))
                                 (sr.has-def? Files Module Name (length Args)))
                            "function table callback must target a source definition")
      (st.pure-closure! Files Module Name (length Args) []
        (and Nested (= (sr.get-or Body "dispatches" jfalse) jtrue)))))

(define st.module-file
  [File | More] Module ->
    (if (= (sr.get File "module") Module) File (st.module-file More Module))
  [] _ -> (sr.fail "pure callback references a missing module"))
(define st.imported?
  _ Module Module -> true
  Files Current Target ->
    (element? Target (sr.array (sr.get (st.module-file Files Current) "imports"))))

(define st.pure-closure!
  Files Module Name Arity Seen Nested ->
    (let Key [Module Name Arity Nested]
      (if (element? Key Seen) true
        (let Definition (sr.lookup-def Files Module Name Arity)
             Pure (sr.require (= (sr.get Definition "purity") "pure")
                              "pure callback closure reaches a non-pure definition")
             NoDispatch (sr.require (or Nested (= (sr.get-or Definition "dispatches" jfalse) jfalse))
                                    "pure callback closure reaches a dispatching definition")
             SeenNow [Key | Seen]
          (st.pure-scan! (sr.get Definition "body") Files Module SeenNow
            (and Nested (= (sr.get-or Definition "dispatches" jfalse) jtrue)))))))

(define st.pure-scan-fields!
  [] _ _ _ _ -> true
  [[_ Value] | More] Files Module Seen Nested ->
    (and (st.pure-scan! Value Files Module Seen Nested)
         (st.pure-scan-fields! More Files Module Seen Nested)))
(define st.pure-scan-list!
  [] _ _ _ _ -> true
  [Value | More] Files Module Seen Nested ->
    (and (st.pure-scan! Value Files Module Seen Nested)
         (st.pure-scan-list! More Files Module Seen Nested)))
(define st.pure-scan!
  [jo Fields] Files Module Seen Nested ->
    (let Node [jo Fields]
         Kind (sr.get-or Node "kind" missing)
         CallOK (st.pure-scan-call! Kind Node Files Module Seen Nested)
      (and CallOK (st.pure-scan-fields! Fields Files Module Seen Nested)))
  [ja Values] Files Module Seen Nested -> (st.pure-scan-list! Values Files Module Seen Nested)
  _ _ _ _ _ -> true)
(define st.pure-scan-call!
  "fun_call" _ _ _ _ Nested ->
    (sr.require Nested "nested function dispatch requires a closed callback proof")
  "local_call" Node Files Module Seen Nested ->
    (let Name (sr.get Node "name")
         Args (sr.array (sr.get Node "args"))
         Callee (sr.callee! Files Module Name (length Args))
      (st.pure-call! Files Module Name (length Args) Seen Nested))
  "remote_call" Node Files Module Seen Nested ->
    (let Target (sr.get Node "module")
         Name (sr.get Node "name")
         Args (sr.array (sr.get Node "args"))
         Pure (sr.require (= (sr.get Node "purity") "pure")
                          "pure callback closure contains a non-pure remote call")
         Imports (sr.require (st.imported? Files Module Target)
                             "pure callback remote dependency is not imported")
         RemotePurity (ss.remote-purity! Node)
         Callee (sr.callee! Files Target Name (length Args))
      (st.pure-call! Files Target Name (length Args) Seen
        (and Nested (= (sr.get-or Node "dispatches" jfalse) jtrue))))
  _ _ _ _ _ _ -> true)
(define st.pure-call!
  Files Module Name Arity Seen Nested ->
    (if (sr.runtime-builtin? Module Name Arity)
      (sr.require (and (not (ss.primitive? Module Name Arity))
                        (or Nested (not (st.callback-builtin? Module Name Arity))))
                   "pure callback closure reaches a sequential or dispatching primitive")
       (st.pure-closure! Files Module Name Arity Seen Nested)))

(define st.callback-builtin?
  "Erlang.erlang" Name Arity -> (sr.named-dispatch? Name Arity)
  "Erlang.maps" "filter" 2 -> true
  "Erlang.maps" Name 3 -> (element? Name ["fold" "intersect_with" "merge_with"])
  _ _ _ -> false)

(define st.apply-fun-entry!
  Entry Files Context ->
    (let Pure (sr.require (= (sr.get Entry "purity") "pure")
                          "apply dispatcher selected a non-pure table entry")
         Nested (element? [nested-pure-dispatch] Context)
         NoDispatch (sr.require (or Nested (= (sr.get-or Entry "dispatches" jfalse) jfalse))
                                "apply dispatcher selected a nested-dispatch table entry")
         Body (sr.get Entry "body")
         Direct (sr.require (and (= (sr.get Body "kind") "remote_call")
                                 (= (sr.get Body "purity") "pure"))
                            "apply dispatcher selected an unsupported table body")
         DispatchMatch (sr.require (= (sr.get-or Entry "dispatches" jfalse)
                                      (sr.get-or Body "dispatches" jfalse))
                                    "callback table entry and body disagree on dispatch")
         TargetModule (sr.get Body "module")
         Imported (sr.require (st.imported? Files "Erlang.program" TargetModule)
                              "function table callback target is not imported")
      (st.pure-callback-target! Body Files Nested)))

(define sr.apply-dispatch?
  [[apply-dispatch] | _] -> true
  [_ | More] -> (sr.apply-dispatch? More)
  [] -> false)

(define st.fun-entries!
  [] _ -> []
  [Entry | More] Files -> (append (st.fun-entry! Entry Files) (st.fun-entries! More Files)))

(define st.fun-table!
  Node Files Module ->
    (let Fields (sr.fields! Node ["kind" "name" "entries" "span"])
         Path (sr.require (= Module "Erlang.program")
                          "function tables are only supported in Erlang.program")
         Name (sr.require (= (sr.get Node "name") "fun_table")
                          "only Erlang.program.fun_table is supported")
         Entries (sr.array (sr.get Node "entries"))
         Keys (st.fun-entries! Entries Files)
      (sr.require (sr.unique? Keys) "duplicate function table entry")))

(define st.fun-entry-key
  Entry -> [(sr.get Entry "module") (sr.get Entry "name")
            (length (sr.array (sr.get Entry "args")))])

(define st.fun-keys-in
  [] -> []
  [Node | More] ->
    (if (= (sr.get Node "kind") "fun_table")
      (append (st.fun-entry-keys (sr.array (sr.get Node "entries"))) (st.fun-keys-in More))
      (st.fun-keys-in More)))
(define st.fun-entry-keys
  [] -> []
  [Entry | More] -> [(st.fun-entry-key Entry) | (st.fun-entry-keys More)])
(define st.fun-keys
  [] -> []
  [File | More] ->
    (append (st.fun-keys-in (sr.array (sr.get File "contents"))) (st.fun-keys More)))

(define st.fun-table-count-in
  [] -> 0
  [Node | More] ->
    (if (= (sr.get Node "kind") "fun_table")
      (+ 1 (st.fun-table-count-in More))
      (st.fun-table-count-in More)))
(define st.fun-table-count
  [] -> 0
  [File | More] ->
    (+ (st.fun-table-count-in (sr.array (sr.get File "contents")))
       (st.fun-table-count More)))

(define st.find-fun-entry
  Module Name Arity Files ->
    (st.find-program-fun-entry Module Name Arity Files))
(define st.find-program-fun-entry
  _ _ _ [] -> missing
  Module Name Arity [File | More] ->
    (if (= (sr.get File "module") "Erlang.program")
      (st.find-fun-in-content Module Name Arity (sr.array (sr.get File "contents")))
      (st.find-program-fun-entry Module Name Arity More)))
(define st.find-fun-in-content
  _ _ _ [] -> missing
  Module Name Arity [Node | Rest] ->
    (if (= (sr.get Node "kind") "fun_table")
      (let Entry (st.find-fun-in-entries Module Name Arity
                    (sr.array (sr.get Node "entries")))
        (if (= Entry missing) (st.find-fun-in-content Module Name Arity Rest) Entry))
      (st.find-fun-in-content Module Name Arity Rest)))
(define st.find-fun-in-entries
  _ _ _ [] -> missing
  Module Name Arity [Entry | More] ->
    (if (and (= (sr.get Entry "module") Module)
             (and (= (sr.get Entry "name") Name)
                  (= (st.count-decimal (length (sr.array (sr.get Entry "args"))) "0") Arity)))
      Entry
      (st.find-fun-in-entries Module Name Arity More)))

\\ Integer segments truncate to their requested width. Little endian emits
\\ complete low bytes first, then the remaining high bits, as Core does.
(define st.integer-segment-bits
  Value Width Little ->
    (let Bits (st.integer-low-bits (sn.mag Value) Width)
         Encoded (if (= (sn.sign Value) "-")
           (st.take-items (sn.bits-plus-one (sn.bits-not Bits)) Width)
           Bits)
      (if Little (st.little-groups Encoded)
        (sn.rev Encoded []))))
(define st.little-groups
  [] -> []
  Bits -> (append (sn.rev (st.take-count 8 Bits) [])
                  (st.little-groups (st.drop-count 8 Bits))))
(define st.integer-low-bits
  _ 0 -> []
  "0" Width -> (st.zeros Width)
  Magnitude Width ->
    (let Pair (sn.div-mag Magnitude "2")
      [(sn.digit (pos (hd (tl Pair)) 0)) |
        (st.integer-low-bits (hd Pair) (- Width 1))]))
(define st.take-items
  _ 0 -> []
  [Bit | More] Width -> [Bit | (st.take-items More (- Width 1))])
(define st.bits-byte
  [] -> 0
  [Bit | More] -> (+ (* Bit (st.pow2 (- (length (cons Bit More)) 1)))
                     (st.bits-byte More)))
(define st.zeros
  0 -> []
  N -> [0 | (st.zeros (- N 1))])
(define st.pack-bits
  [] -> []
  [A B C D E F G H | More] ->
    [(sn.small-decimal (st.bits-byte [A B C D E F G H])) | (st.pack-bits More)]
  Bits -> [(sn.small-decimal (st.bits-byte (append Bits (st.zeros (- 8 (length Bits))))))])
(define st.bits-last-count
  Bits ->
    (let Pair (sn.div-mag (sn.small-decimal (length Bits)) "8")
      (hd (tl Pair))))
(define st.pack-bitstring
  Bits -> [ev-bitstring (st.pack-bits Bits) (st.bits-last-count Bits)])

(define st.small-div
  Value Divisor ->
    (sn.small-from-mag
      (hd (sn.div-mag (sn.small-decimal Value) (sn.small-decimal Divisor)))))
(define st.small-rem
  Value Divisor ->
    (sn.small-from-mag
      (hd (tl (sn.div-mag (sn.small-decimal Value) (sn.small-decimal Divisor))))))
(define st.utf8-bytes
  Value ->
    (if (< Value 128) [Value]
      (if (< Value 2048)
        [(+ 192 (st.small-div Value 64)) (+ 128 (st.small-rem Value 64))]
        (if (< Value 65536)
          [(+ 224 (st.small-div Value 4096))
           (+ 128 (st.small-rem (st.small-div Value 64) 64))
           (+ 128 (st.small-rem Value 64))]
          [(+ 240 (st.small-div Value 262144))
           (+ 128 (st.small-rem (st.small-div Value 4096) 64))
           (+ 128 (st.small-rem (st.small-div Value 64) 64))
           (+ 128 (st.small-rem Value 64))]))))
(define st.byte-list-bits
  [] -> []
  [Byte | More] ->
    (append (st.byte-to-bits (sn.small-decimal Byte)) (st.byte-list-bits More)))
(define st.utf8-bits
  Value -> (st.byte-list-bits (st.utf8-bytes Value)))
(define st.utf16-bits
  Value Little ->
    (if (< Value 65536)
      (st.integer-segment-bits (sn.small-decimal Value) 16 Little)
      (let Offset (- Value 65536)
           High (+ 55296 (st.small-div Offset 1024))
           Low (+ 56320 (st.small-rem Offset 1024))
        (append (st.integer-segment-bits (sn.small-decimal High) 16 Little)
                (st.integer-segment-bits (sn.small-decimal Low) 16 Little)))))
(define st.utf32-bits
  Value Little -> (st.integer-segment-bits (sn.small-decimal Value) 32 Little))
(define st.utf-segment-bits
  "utf8" Value _ -> (st.utf8-bits Value)
  "utf16" Value Little -> (st.utf16-bits Value Little)
  "utf32" Value Little -> (st.utf32-bits Value Little))

(define st.json-pairs!
  [] _ -> true
  [Entry | More] Env ->
    (let Fields (sr.fields! Entry ["key" "value" "span"])
      (and (sr.value! (sr.get Entry "key") Env)
           (and (sr.value! (sr.get Entry "value") Env) (st.json-pairs! More Env))))
  _ _ -> (sr.fail "malformed map entries"))

(define st.float-field!
  Value Limit Message ->
    (sr.require (and (not (= (sn.sign Value) "-"))
                     (= (sn.compare-int Value Limit) lt)) Message))

(define st.eval-value-kind
  "float" Node _ ->
    [ev-float (sr.get Node "negative") (sr.integer (sr.get Node "exponent"))
              (sr.integer (sr.get Node "fraction"))]
  "bitstring" Node _ ->
    [ev-bitstring (st.bitstring-bytes (sr.array (sr.get Node "bytes")))
                  (sr.integer (sr.get Node "last_bits"))]
  "function" Node Env ->
    [ev-function (sr.get Node "external") (sr.get Node "module") (sr.get Node "name")
                 (sr.integer (sr.get Node "arity"))
                 (sr.eval-values (sr.array (sr.get Node "captures")) Env)]
  "tuple" Node Env -> [ev-tuple (sr.eval-values (sr.array (sr.get Node "elements")) Env)]
  "map" Node Env -> [ev-map (st.eval-pairs (sr.array (sr.get Node "entries")) Env)]
  "var" Node Env -> (sr.eval-value-kind "var" Node Env)
  "integer" Node Env -> (sr.eval-value-kind "integer" Node Env)
  "atom" Node Env -> (sr.eval-value-kind "atom" Node Env)
  "nil" Node Env -> (sr.eval-value-kind "nil" Node Env)
  "cons" Node Env -> (sr.eval-value-kind "cons" Node Env)
  _ _ _ -> (sr.fail "unsupported value reached evaluation"))

(define st.eval-pairs
  [] _ -> []
  [Entry | More] Env -> (append (st.eval-pairs More Env)
    [[(sr.eval-value (sr.get Entry "key") Env) (sr.eval-value (sr.get Entry "value") Env)]])
  _ _ -> (sr.fail "malformed map entries"))

(define st.pattern-kind
  "float" Node _ -> (do (st.value-kind! "float" Node []) [])
  "bitstring" Node _ -> (do (st.value-kind! "bitstring" Node []) [])
  "bitstring_pattern" Node _ ->
    (let Fields (sr.fields! Node ["kind" "segments" "span"])
      (st.bitstring-pattern-binders! (sr.array (sr.get Node "segments"))))
  "wildcard" Node _ -> (let Fields (sr.fields! Node ["kind" "span"]) [])
  "alias" Node Env ->
    (let Fields (sr.fields! Node ["kind" "var" "pattern" "span"])
      (append [(sr.binder (sr.get Node "var"))] (sr.pattern-binders (sr.get Node "pattern") Env)))
  "tuple" Node Env ->
    (let Fields (sr.fields! Node ["kind" "elements" "pooled" "span"])
      (sr.patterns-binders (sr.array (sr.get Node "elements")) Env))
  "map" Node Env ->
    (let Fields (sr.fields! Node ["kind" "entries" "pooled" "span"])
      (st.pattern-pair-binders (sr.array (sr.get Node "entries")) Env))
  _ _ _ -> (sr.fail "unsupported leanJ pattern"))

(define st.bitstring-pattern-binders!
  Segments ->
    (let Width (st.bitstring-pattern-width! Segments)
         WidthOK (sr.require (<= Width 4096) "bitstring pattern exceeds the supported width")
      (st.bitstring-pattern-binders Segments)))
(define st.bitstring-pattern-width!
  [] -> 0
  [Segment | More] ->
    (let Type (sr.get Segment "type")
         Width (if (= Type "integer") (st.integer-pattern-width! Segment)
           (if (element? Type ["utf8" "utf16" "utf32"])
             (st.utf-pattern-width! Segment)
             (if (= Type "binary") (st.binary-pattern-width! Segment More)
               (if (= Type "float") (st.float-pattern-width! Segment)
                 (sr.fail "unsupported bitstring pattern segment type")))))
      (+ Width (st.bitstring-pattern-width! More)))
  _ -> (sr.fail "bitstring pattern segments must be an array"))
(define st.integer-pattern-width!
  Segment ->
    (let Fields (sr.fields! Segment ["endian" "signed" "size" "span" "type" "unit" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "bitstring pattern endian must be big or little")
         Signed (sr.require (element? (sr.get Segment "signed") [jtrue jfalse])
                            "bitstring pattern signed flag must be boolean")
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "bitstring pattern unit must be between 1 and 256")
         Unit (sn.small-from-mag UnitText)
         SizeNode (sr.get Segment "size")
         SizeKind (sr.require (element? (sr.get SizeNode "kind") ["integer" "var"])
                              "bitstring pattern width must be an integer or scoped variable")
         SizeFields (if (= (sr.get SizeNode "kind") "var")
                      (sr.fields! SizeNode ["kind" "name" "span"])
                      (sr.fields! SizeNode ["kind" "value" "span"]))
         Value (st.bitstring-pattern-value! (sr.get Segment "value"))
      (if (= (sr.get SizeNode "kind") "integer")
        (let Size (sr.integer (sr.get SizeNode "value"))
             SizeOK (sr.require (not (= (sn.compare-int Size "0") lt))
                                "bitstring pattern size must be nonnegative")
             WidthText (st.segment-width Size Unit)
             WidthOK (sr.require (not (= (sn.compare-int WidthText "4096") gt))
                                 "bitstring pattern segment width exceeds the supported limit")
          (sn.small-from-mag WidthText))
        0)))
(define st.utf-pattern-width!
  Segment ->
    (let Fields (sr.fields! Segment ["endian" "span" "type" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "UTF pattern endian must be big or little")
         Value (st.bitstring-pattern-value! (sr.get Segment "value"))
      32))
(define st.float-pattern-width!
  Segment ->
    (let Fields (sr.fields! Segment ["endian" "size" "span" "type" "unit" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "float pattern endian must be big or little")
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "float pattern unit must be between 1 and 256")
         Size (sr.get Segment "size")
         Kind (sr.get Size "kind")
         SizeFields (if (= Kind "var") (sr.fields! Size ["kind" "name" "span"])
                      (sr.fields! Size ["kind" "value" "span"]))
         SizeKind (sr.require (element? Kind ["integer" "var"])
                              "float pattern size must be an integer or scoped variable")
         Value (st.float-pattern-value! (sr.get Segment "value"))
      (if (= Kind "integer")
        (let SizeText (sr.integer (sr.get Size "value"))
             SizeOK (sr.require (not (= (sn.compare-int SizeText "0") lt))
                                "float pattern size must be nonnegative")
             WidthText (st.segment-width SizeText (sn.small-from-mag UnitText))
             WidthOK (sr.require (not (= (sn.compare-int WidthText "4096") gt))
                                 "float pattern width exceeds the supported limit")
          (sn.small-from-mag WidthText))
        0)))
(define st.float-pattern-value!
  Node ->
    (if (= (sr.get Node "kind") "var") (sr.binder Node)
      (if (= (sr.get Node "kind") "float")
        (do (sr.value! Node []) [])
        (sr.fail "float pattern value must be a variable or finite float"))))
(define st.binary-pattern-width!
  Segment More ->
    (let Fields (sr.fields! Segment ["size" "span" "type" "unit" "value"])
         Size (sr.get Segment "size")
         Kind (sr.get Size "kind")
         SizeFields (if (= Kind "var") (sr.fields! Size ["kind" "name" "span"])
                      (sr.fields! Size ["kind" "value" "span"]))
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "binary tail unit must be between 1 and 256")
         Value (st.bitstring-tail-pattern-value! (sr.get Segment "value"))
      (if (= Kind "atom")
        (do (sr.require (and (= (sr.get Size "value") "all") (= More []))
                        "only all-sized binary tails may end a pattern") 0)
        (if (= Kind "integer")
          (let SizeText (sr.integer (sr.get Size "value"))
               SizeOK (sr.require (not (= (sn.compare-int SizeText "0") lt))
                                  "binary pattern size must be nonnegative")
               WidthText (st.segment-width SizeText (sn.small-from-mag UnitText))
               WidthOK (sr.require (not (= (sn.compare-int WidthText "4096") gt))
                                   "binary pattern segment width exceeds the supported limit")
            (sn.small-from-mag WidthText))
          (if (= Kind "var") 0
            (sr.fail "binary pattern size must be all, an integer, or a variable"))))))
(define st.bitstring-tail-pattern-value!
  Node ->
    (if (= (sr.get Node "kind") "var") (sr.binder Node)
      (if (= (sr.get Node "kind") "wildcard")
        (do (sr.fields! Node ["kind" "span"]) [])
        (sr.fail "bitstring tail pattern must be a variable or wildcard"))))
(define st.bitstring-pattern-value!
  Node ->
    (let Kind (sr.get Node "kind")
      (if (= Kind "var") (sr.binder Node)
        (if (= Kind "integer") (do (sr.value! Node []) [])
          (sr.fail "bitstring pattern values must be variables or integer literals")))))
(define st.bitstring-pattern-binders
  [] -> []
  [Segment | More] ->
    (let Value (sr.get Segment "value")
      (append (if (= (sr.get Value "kind") "var") [(sr.binder Value)] [])
              (st.bitstring-pattern-binders More))))

(define st.pattern-pair-binders
  [] _ -> []
  [Entry | More] Env ->
    (let Fields (sr.fields! Entry ["key" "value" "span"])
      (do (sr.value! (sr.get Entry "key") Env)
          (append (sr.pattern-binders (sr.get Entry "value") Env) (st.pattern-pair-binders More Env))))
  _ _ -> (sr.fail "malformed map pattern entries"))

(define st.shape
  [ev-tuple _] -> tuple
  [ev-map _] -> map
  Value -> (sr.shape Value))

(define st.order
  Left Right Exact -> (st.order-in-context Left Right Exact []))

(define st.order-in-context
  Same Same _ _ -> eq
  Left Right Exact Context ->
    (let A (st.order-rank (sr.shape-in-context Left Context) Exact)
         B (st.order-rank (sr.shape-in-context Right Context) Exact)
      (if (or (= A unknown) (= B unknown)) unknown
        (let Rank (st.host-order A B)
          (if (= Rank eq) (st.order-same-rank Left Right Exact Context) Rank)))))

(define st.order-rank
  integer _ -> 0
  float true -> 1
  float false -> 0
  atom _ -> 2
  reference _ -> 3
  function _ -> 4
  pid _ -> 5
  tuple _ -> 6
  map _ -> 7
  nil _ -> 8
  cons _ -> 9
  bitstring _ -> 10
  _ _ -> unknown)

(define st.host-order
  A B -> (if (< A B) lt (if (> A B) gt eq)))

(define st.order-same-rank
  [ev-atom A] [ev-atom B] _ _ -> (st.order-bytes (st.string-codes A) (st.string-codes B))
  [ev-float AS "0" "0"] [ev-float BS "0" "0"] true _ ->
    (if (= AS BS) eq (if (= AS jtrue) lt gt))
  [ev-function External Module Name Arity A] [ev-function External Module Name Arity B] Exact Context ->
    (st.order-list A B Exact Context)
  [ev-tuple A] [ev-tuple B] Exact Context ->
    (let Size (st.host-order (length A) (length B))
      (if (= Size eq) (st.order-list A B Exact Context) Size))
  [ev-cons AH AT] [ev-cons BH BT] Exact Context ->
    (let Head (st.order-in-context AH BH Exact Context)
      (if (= Head eq) (st.order-in-context AT BT Exact Context) Head))
  [ev-bitstring A AL] [ev-bitstring B BL] _ _ ->
    (st.order-bytes
      (st.take-count (sn.small-from-mag (st.bitstring-size A AL)) (st.bytes-to-bits A))
      (st.take-count (sn.small-from-mag (st.bitstring-size B BL)) (st.bytes-to-bits B)))
  [ev-map A] [ev-map B] Exact Context ->
    (st.order-maps (st.order-map-view A Context) (st.order-map-view B Context) Exact Context)
  A B _ Context ->
    (let Concrete (sn.compare-number A B)
      (if (= Concrete unknown) (sn.refined-integer-order A B Context) Concrete)))

(define st.order-bytes
  [] [] -> eq
  [] _ -> lt
  _ [] -> gt
  [A | As] [B | Bs] ->
    (let Current (st.host-order A B)
      (if (= Current eq) (st.order-bytes As Bs) Current)))

(define st.order-list
  [] [] _ _ -> eq
  [] _ _ _ -> lt
  _ [] _ _ -> gt
  [A | As] [B | Bs] Exact Context ->
    (let Current (st.order-in-context A B Exact Context)
      (if (= Current eq) (st.order-list As Bs Exact Context) Current)))

(define st.order-map-view
  [] _ -> [ordered []]
  [Pair | More] Context -> (st.order-map-insert Pair (st.order-map-view More Context) Context))

(define st.order-map-insert
  Pair [ordered []] _ -> [ordered [Pair]]
  [Key Value] [ordered [[Other OtherValue] | More]] Context ->
    (let Order (st.order-in-context Key Other true Context)
      (cases
        (= Order lt) [ordered [[Key Value] [Other OtherValue] | More]]
        (= Order eq) [ordered [[Key Value] | More]]
        (= Order gt) (st.order-map-prepend [Other OtherValue]
                       (st.order-map-insert [Key Value] [ordered More] Context))
        true unknown))
  _ _ _ -> unknown)

(define st.order-map-prepend
  Pair [ordered Pairs] -> [ordered [Pair | Pairs]]
  _ _ -> unknown)

(define st.order-maps
  [ordered A] [ordered B] Exact Context ->
    (let Size (st.host-order (length A) (length B))
      (if (= Size eq)
        (let Keys (st.order-list (map (/. Pair (hd Pair)) A) (map (/. Pair (hd Pair)) B) true Context)
          (if (= Keys eq) (st.order-list (map (/. Pair (hd (tl Pair))) A)
                                          (map (/. Pair (hd (tl Pair))) B) Exact Context)
            Keys))
        Size))
  _ _ _ _ -> unknown)

(define st.equal
  [ev-tuple A] [ev-tuple B] Context Exact -> (st.equal-list A B Context Exact)
  [ev-map A] [ev-map B] Context Exact -> (st.equal-map A B Context Exact)
  Left Right Context Exact -> (sr.equal Left Right Context Exact))

(define st.equal-list
  [] [] _ _ -> yes
  [A | As] [B | Bs] Context Exact ->
    (sr.and-status (st.equal A B Context Exact) (st.equal-list As Bs Context Exact))
  _ _ _ _ -> no)

(define st.equal-map
  Left Right Context Exact ->
    (st.equal-map-visible (st.visible Left) (st.visible Right) Context Exact))
(define st.equal-map-visible
  [visible A] [visible B] Context Exact ->
    (if (= (length A) (length B)) (st.equal-map-entries A B Context Exact) no)
  _ _ _ _ -> unknown)
(define st.equal-map-entries
  [] _ _ _ -> yes
  [[K V] | More] Right Context Exact ->
    (let Found (st.map-find K Right Context)
      (st.equal-map-binding Found V More Right Context Exact)))
(define st.equal-map-binding
  absent _ _ _ _ _ -> no
  unknown _ _ _ _ _ -> unknown
  [found Value] Expected More Right Context Exact ->
    (sr.and-status (st.equal Expected Value Context Exact)
                   (st.equal-map-entries More Right Context Exact)))

(define st.byte-to-bits
  Byte -> (sn.rev (sn.pad-bits (sn.bits-mag Byte) 8) []))
(define st.bytes-to-bits
  [] -> []
  [Byte | More] -> (append (st.byte-to-bits Byte) (st.bytes-to-bits More)))
(define st.take-count
  0 _ -> []
  N [Bit | More] -> [Bit | (st.take-count (- N 1) More)]
  _ [] -> [])
(define st.drop-count
  0 Bits -> Bits
  N [_ | More] -> (st.drop-count (- N 1) More)
  _ [] -> [])
(define st.decode-segment
  Bits Signed Little ->
    (let Unsigned (if Little (st.decode-little-bits Bits)
                     (sn.bits-value (sn.rev Bits [])))
         Width (length Bits)
      (if (and (= Signed jtrue) (> Width 0))
        (let Threshold (st.pow2-decimal (- Width 1))
          (if (= (sn.compare-int Unsigned Threshold) lt) Unsigned
            (cn "-" (sn.sub-mag (st.pow2-decimal Width) Unsigned))))
        Unsigned)))
(define st.decode-little-bits
  Bits -> (st.decode-little-groups Bits "0" "1"))
(define st.decode-little-groups
  [] Value _ -> Value
  Bits Value Factor ->
    (let Chunk (st.take-count 8 Bits)
         Remaining (st.drop-count 8 Bits)
         ChunkValue (sn.bits-value (sn.rev Chunk []))
         Added (sn.add-signed Value (sn.multiply-mag ChunkValue Factor))
         NextFactor (sn.multiply-mag Factor "256")
      (st.decode-little-groups Remaining Added NextFactor)))
(define st.match-bitstring-pattern
  Pattern [ev-bitstring Bytes LastBits] Context ->
    (let Segments (sr.array (sr.get Pattern "segments"))
         Width (st.bitstring-pattern-width! Segments)
         Size (st.bitstring-size Bytes LastBits)
      (if (= (sn.compare-int Size "4096") gt) unknown
        (let Bits (st.take-count (sn.small-from-mag Size) (st.bytes-to-bits Bytes))
          (st.match-bitstring-segments Segments Bits (st.pattern-size-env Context)))))
  Pattern [ev-var [utf8-prefix Scalar Tail]] Context ->
    (st.match-symbolic-utf8 (sr.array (sr.get Pattern "segments")) Scalar Tail Context)
  Pattern [ev-var [byte-prefix Bytes Tail]] _ ->
    (st.match-byte-prefix (sr.array (sr.get Pattern "segments")) Bytes Tail)
  _ Value Context -> (sr.constructor-mismatch bitstring Value Context))
(define st.match-byte-prefix
  Segments Bytes Tail -> (st.match-known-prefix Segments (st.bytes-to-bits Bytes) Tail))
(define st.match-known-prefix
  [] [_ | _] _ -> no
  [] [] _ -> unknown
  [Segment] Bits Tail ->
    (if (= (sr.get Segment "type") "binary")
      (st.match-known-prefix-tail Segment (st.pack-bitstring Bits) Tail)
      (st.match-byte-prefix-step Segment [] Bits Tail))
  [Segment | More] Bits Tail ->
    (st.match-byte-prefix-step Segment More Bits Tail))
(define st.match-known-prefix-tail
  Segment [ev-bitstring [] "0"] Tail -> (st.match-symbolic-utf8-tail Segment Tail)
  Segment [ev-bitstring Bytes "0"] Tail ->
    (st.match-symbolic-utf8-tail Segment [ev-var [byte-prefix Bytes Tail]])
  _ _ _ -> unknown)
(define st.match-byte-prefix-step
  Segment More Bits Tail ->
    (if (and (= (sr.get Segment "type") "integer")
             (= (sr.get (sr.get Segment "size") "kind") "integer"))
      (st.match-byte-prefix-integer Segment More Bits Tail
        (st.integer-pattern-width! Segment))
      unknown))
(define st.match-byte-prefix-integer
  Segment More Bits Tail Width ->
    (if (<= Width (length Bits))
      (let Decoded (st.decode-segment (st.take-count Width Bits)
                     (sr.get Segment "signed") (= (sr.get Segment "endian") "little"))
        (st.match-byte-prefix-continue
          (st.match-bitstring-value (sr.get Segment "value") Decoded)
          More (st.drop-count Width Bits) Tail))
      unknown))
(define st.match-byte-prefix-continue
  [matched Bindings] More Bits Tail ->
    (sr.combine-match [matched Bindings] (st.match-known-prefix More Bits Tail))
  Result _ _ _ -> Result)
(define st.match-symbolic-utf8
  [First] Scalar [ev-bitstring [] "0"] Context ->
    (st.match-symbolic-utf8-scalar First Scalar Context)
  [First TailSegment] Scalar Tail Context ->
    (sr.combine-match (st.match-symbolic-utf8-scalar First Scalar Context)
      (st.match-symbolic-utf8-tail TailSegment Tail))
  _ _ _ _ -> unknown)
(define st.match-symbolic-utf8-scalar
  Segment Scalar Context ->
    (if (= (sr.get Segment "type") "utf8")
      (st.match-pattern (sr.get Segment "value") Scalar Context)
      unknown))
(define st.match-symbolic-utf8-tail
  Segment Tail ->
    (if (= (sr.get Segment "type") "binary")
      (let Size (sr.get Segment "size")
           Unit (sr.integer (sr.get Segment "unit"))
        (if (and (and (= (sr.get Size "kind") "atom") (= (sr.get Size "value") "all"))
                 (element? Unit ["1" "8"]))
          (st.match-bitstring-tail-value (sr.get Segment "value") Tail)
          unknown))
      unknown))

(define st.pattern-size-env
  [] -> []
  [[[sc-pattern-env] Env] | _] -> Env
  [_ | More] -> (st.pattern-size-env More))
(define st.match-bitstring-segments
  [] [] _ -> [matched []]
  [] _ _ -> no
  [Segment | More] Bits SizeEnv ->
    (let Type (sr.get Segment "type")
      (if (= Type "integer")
        (st.match-integer-pattern-segment Segment More Bits SizeEnv)
        (if (= Type "float")
          (st.match-float-pattern-segment Segment More Bits SizeEnv)
          (if (element? Type ["utf8" "utf16" "utf32"])
            (st.match-utf-pattern-segment Segment More Bits SizeEnv)
            (st.match-bitstring-binary-segment Segment More Bits SizeEnv)))))
  _ _ _ -> no)
(define st.match-integer-pattern-segment
  Segment More Bits SizeEnv ->
    (let Size (st.binary-pattern-size (sr.get Segment "size") SizeEnv)
      (st.match-integer-pattern-size Size Segment More Bits SizeEnv)))
(define st.match-integer-pattern-size
  [size SizeText] Segment More Bits SizeEnv ->
    (if (= (sn.compare-int SizeText "0") lt) no
      (let Unit (sn.small-from-mag (sr.integer (sr.get Segment "unit")))
           WidthText (st.segment-width SizeText Unit)
        (if (= (sn.compare-int WidthText "4096") gt) unknown
          (let Width (sn.small-from-mag WidthText)
            (if (> Width (length Bits)) no
              (let Prefix (st.take-count Width Bits)
                   Remaining (st.drop-count Width Bits)
                   Decoded (st.decode-segment Prefix (sr.get Segment "signed")
                             (= (sr.get Segment "endian") "little"))
                   Match (st.match-bitstring-value (sr.get Segment "value") Decoded)
                (st.match-bitstring-continue Match More Remaining SizeEnv)))))))
  unknown _ _ _ _ -> unknown
  invalid _ _ _ _ -> no)
(define st.match-float-pattern-segment
  Segment More Bits SizeEnv ->
    (let Size (st.binary-pattern-size (sr.get Segment "size") SizeEnv)
      (st.match-float-pattern-size Size Segment More Bits SizeEnv)))
(define st.match-float-pattern-size
  [size SizeText] Segment More Bits SizeEnv ->
    (if (= (sn.compare-int SizeText "0") lt) no
      (let Unit (sn.small-from-mag (sr.integer (sr.get Segment "unit")))
           WidthText (st.segment-width SizeText Unit)
           Little (= (sr.get Segment "endian") "little")
        (if (= (sn.compare-int WidthText "4096") gt) unknown
          (let Width (sn.small-from-mag WidthText)
            (if (= Width 64) (st.match-float64-bits Segment More Bits Little SizeEnv)
              (if (= Width 0)
                (st.match-float-value [ev-float jfalse "0" "0"]
                  (sr.get Segment "value") More Bits SizeEnv)
                (if (element? Width [16 32])
                  (st.match-narrow-float-bits Segment More Bits Little SizeEnv Width)
                  no)))))))
  unknown _ _ _ _ -> unknown
  invalid _ _ _ _ -> no)
(define st.match-float64-bits
  Segment More Bits Little SizeEnv ->
    (if (< (length Bits) 64) no
      (let Prefix (st.take-count 64 Bits)
           Remaining (st.drop-count 64 Bits)
           Encoded (st.decode-segment Prefix jfalse Little)
           ExpAndFrac (sn.div-mag Encoded "4503599627370496")
           SignAndExp (sn.div-mag (hd ExpAndFrac) "2048")
           Exponent (hd (tl SignAndExp))
           Sign (if (= (hd SignAndExp) "1") jtrue jfalse)
           Fraction (hd (tl ExpAndFrac))
        (if (= Exponent "2047") no
          (st.match-float-value [ev-float Sign Exponent Fraction]
            (sr.get Segment "value") More Remaining SizeEnv)))))
(define st.match-narrow-float-bits
  Segment More Bits Little SizeEnv Width ->
    (if (< (length Bits) Width) no
      (let Params (st.narrow-float-params Width)
           Precision (hd Params)
           ExponentBits (if (= Width 16) 5 8)
           Prefix (st.take-count Width Bits)
           Remaining (st.drop-count Width Bits)
           Encoded (st.decode-segment Prefix jfalse Little)
           ExpAndFrac (sn.div-mag Encoded (st.pow2-decimal Precision))
           SignAndExp (sn.div-mag (hd ExpAndFrac) (st.pow2-decimal ExponentBits))
           Exponent (hd (tl SignAndExp))
           Sign (if (= (hd SignAndExp) "1") jtrue jfalse)
           Fraction (hd (tl ExpAndFrac))
        (if (= Exponent (sn.sub-mag (st.pow2-decimal ExponentBits) "1")) no
          (let Value (st.widen-float-fields Sign Exponent Fraction Width)
            (st.match-float-value Value (sr.get Segment "value") More Remaining SizeEnv))))))
(define st.widen-float-fields
  Sign "0" "0" _ -> [ev-float Sign "0" "0"]
  Sign "0" Fraction Width ->
    (let Params (st.narrow-float-params Width)
         Precision (hd Params)
         Minimum (hd (tl Params))
         FractionWidth (length (sn.bits-mag Fraction))
         Exponent (+ Minimum (- 0 Precision) FractionWidth 1022)
         Significand (sn.left-shift-mag Fraction (- 53 FractionWidth))
         Fraction64 (sn.sub-mag Significand "4503599627370496")
      [ev-float Sign (sn.small-decimal Exponent) Fraction64])
  Sign Exponent Fraction Width ->
    (let Params (st.narrow-float-params Width)
         Precision (hd Params)
         Bias (hd (tl (tl (tl Params))))
         Binary64Exponent (+ (- (sn.small-from-mag Exponent) Bias) 1023)
         Fraction64 (sn.left-shift-mag Fraction (- 52 Precision))
      [ev-float Sign (sn.small-decimal Binary64Exponent) Fraction64]))
(define st.match-float-value
  Value Pattern More Remaining SizeEnv ->
    (let Match (if (= (sr.get Pattern "kind") "var")
                 [matched [[(sr.binder Pattern) Value]]]
                 (sr.match-status (sr.equal (st.eval-value-kind "float" Pattern []) Value [] true)))
      (st.match-bitstring-continue Match More Remaining SizeEnv)))
(define st.match-bitstring-continue
  [matched Bindings] More Bits SizeEnv ->
    (sr.combine-match [matched Bindings]
      (st.match-bitstring-segments More Bits (append Bindings SizeEnv)))
  no _ _ _ -> no
  _ _ _ _ -> unknown)
(define st.match-bitstring-value
  Pattern Decoded ->
    (if (= (sr.get Pattern "kind") "var")
      [matched [[(sr.binder Pattern) [ev-int Decoded]]]]
      (if (= (sr.integer (sr.get Pattern "value")) Decoded) [matched []] no)))
(define st.match-bitstring-tail
  Segment Bits ->
    (let Unit (sn.small-from-mag (sr.integer (sr.get Segment "unit")))
         Value (st.pack-bitstring Bits)
         Match (st.match-bitstring-tail-value (sr.get Segment "value") Value)
      (if (= (st.small-rem (length Bits) Unit) 0) Match no)))
(define st.match-bitstring-binary-segment
  Segment More Bits SizeEnv ->
    (let SizeNode (sr.get Segment "size")
      (if (and (= (sr.get SizeNode "kind") "atom")
               (= (sr.get SizeNode "value") "all"))
        (st.match-bitstring-tail Segment Bits)
        (st.match-bitstring-sized-segment Segment More Bits SizeEnv))))
(define st.match-bitstring-sized-segment
  Segment More Bits SizeEnv ->
    (let Size (st.binary-pattern-size (sr.get Segment "size") SizeEnv)
      (st.match-bitstring-sized-value Size Segment More Bits SizeEnv)))
(define st.binary-pattern-size
  Node Env ->
    (if (= (sr.get Node "kind") "integer") [size (sr.integer (sr.get Node "value"))]
      (if (= (sr.get Node "kind") "var")
        (st.binary-pattern-env-size (sr.eval-value Node Env))
        invalid)))
(define st.binary-pattern-env-size
  [ev-int Size] -> [size Size]
  [ev-add _ _] -> unknown
  Value -> (if (= (sr.shape Value) unknown) unknown invalid))
(define st.match-bitstring-sized-value
  [size SizeText] Segment More Bits SizeEnv ->
    (if (= (sn.compare-int SizeText "0") lt) no
      (let UnitText (sr.integer (sr.get Segment "unit"))
           WidthText (st.segment-width SizeText (sn.small-from-mag UnitText))
        (if (= (sn.compare-int WidthText "4096") gt) unknown
          (let Width (sn.small-from-mag WidthText)
            (if (> Width (length Bits)) no
              (let Prefix (st.take-count Width Bits)
                   Remaining (st.drop-count Width Bits)
                   Matched (st.match-bitstring-tail-value (sr.get Segment "value")
                             (st.pack-bitstring Prefix))
                (st.match-bitstring-continue Matched More Remaining SizeEnv)))))))
  unknown _ _ _ _ -> unknown
  invalid _ _ _ _ -> no)
(define st.match-bitstring-tail-value
  Pattern Value ->
    (if (= (sr.get Pattern "kind") "var")
      [matched [[(sr.binder Pattern) Value]]]
      [matched []]))
(define st.match-utf-pattern-segment
  Segment More Bits SizeEnv ->
    (let Type (sr.get Segment "type")
         Little (= (sr.get Segment "endian") "little")
         Match (if (= Type "utf8") (st.match-utf8-bits Bits)
           (if (= Type "utf16") (st.match-utf16-bits Bits Little)
             (st.match-utf32-bits Bits Little)))
      (st.match-utf-segment-value Match (sr.get Segment "value") More SizeEnv)))
(define st.match-utf-segment-value
  [utf Value Rest] Pattern More SizeEnv ->
    (let Matched (st.match-bitstring-value Pattern (sn.small-decimal Value))
      (st.match-bitstring-continue Matched More Rest SizeEnv))
  _ _ _ _ -> no)
(define st.match-utf8-bits
  Bits ->
    (let FirstBits (st.take-count 8 Bits)
         First (if (= (length FirstBits) 8) (st.bits-byte FirstBits) -1)
         Count (if (< First 128) 1
           (if (and (>= First 194) (<= First 223)) 2
             (if (and (>= First 224) (<= First 239)) 3
               (if (and (>= First 240) (<= First 244)) 4 0))))
         Width (* Count 8)
         Encoded (st.take-count Width Bits)
         Bytes (st.utf8-take-bytes Encoded Count)
         Value (st.utf8-decode Bytes)
      (if (and (not (= Count 0))
               (and (= (length Encoded) Width) (st.utf8-valid-bytes Bytes)))
        [utf Value (st.drop-count Width Bits)] no)))
(define st.utf8-take-bytes
  _ 0 -> []
  Bits Count ->
    [(st.bits-byte (st.take-count 8 Bits)) |
      (st.utf8-take-bytes (st.drop-count 8 Bits) (- Count 1))])
(define st.utf8-valid-bytes
  [First] -> (< First 128)
  [First Second] ->
    (and (>= First 194) (and (<= First 223) (st.utf8-continuations [Second])))
  [First Second Third] ->
    (and (>= First 224) (and (<= First 239)
      (and (st.utf8-continuations [Second Third])
        (and (if (= First 224) (>= Second 160) true)
          (if (= First 237) (<= Second 159) true)))))
  [First Second Third Fourth] ->
    (and (>= First 240) (and (<= First 244)
      (and (st.utf8-continuations [Second Third Fourth])
        (and (if (= First 240) (>= Second 144) true)
          (if (= First 244) (<= Second 143) true)))))
  _ -> false)
(define st.utf8-continuations
  [] -> true
  [Byte | More] ->
    (and (>= Byte 128) (and (<= Byte 191) (st.utf8-continuations More)))
  _ -> false)
(define st.utf8-decode
  [First] -> First
  [First Second] -> (+ (* (- First 192) 64) (- Second 128))
  [First Second Third] -> (+ (* (- First 224) 4096)
    (+ (* (- Second 128) 64) (- Third 128)))
  [First Second Third Fourth] -> (+ (* (- First 240) 262144)
    (+ (* (- Second 128) 4096) (+ (* (- Third 128) 64) (- Fourth 128))))
  _ -> 0)
(define st.unicode-scalar?
  Value -> (and (>= Value 0)
    (and (<= Value 1114111) (or (< Value 55296) (> Value 57343)))))
(define st.match-utf16-bits
  Bits Little ->
    (if (< (length Bits) 16) no
      (let FirstBits (st.take-count 16 Bits)
           First (sn.small-from-mag (st.decode-segment FirstBits jfalse Little))
           Rest (st.drop-count 16 Bits)
        (if (and (>= First 55296) (<= First 56319))
          (if (< (length Rest) 16) no
            (let SecondBits (st.take-count 16 Rest)
                 Second (sn.small-from-mag (st.decode-segment SecondBits jfalse Little))
              (if (and (>= Second 56320) (<= Second 57343))
                [utf (+ 65536 (+ (* (- First 55296) 1024) (- Second 56320)))
                  (st.drop-count 16 Rest)] no)))
          (if (st.unicode-scalar? First) [utf First Rest] no)))))
(define st.match-utf32-bits
  Bits Little ->
    (if (< (length Bits) 32) no
      (let Prefix (st.take-count 32 Bits)
           Value (sn.small-from-mag (st.decode-segment Prefix jfalse Little))
        (if (st.unicode-scalar? Value)
          [utf Value (st.drop-count 32 Bits)] no))))

(define st.match-kind
  "float" Pattern Value Context ->
    (sr.match-status (sr.equal (st.eval-value-kind "float" Pattern []) Value Context true))
  "wildcard" _ _ _ -> [matched []]
  "alias" Pattern Value Context ->
    (let Alias (sr.binder (sr.get Pattern "var"))
      (st.alias-match Alias (st.match-pattern (sr.get Pattern "pattern") Value Context) Value))
  "tuple" Pattern [ev-tuple Values] Context ->
    (let Patterns (sr.array (sr.get Pattern "elements"))
      (if (= (length Patterns) (length Values))
          (st.match-patterns Patterns Values Context)
          no))
  "tuple" Pattern [ev-var Name] Context ->
    (if (= (sr.refinement Name Context) [not-tuple-arity (length (sr.array (sr.get Pattern "elements")))])
      no
      (sr.constructor-mismatch tuple [ev-var Name] Context))
  "tuple" _ Value Context -> (sr.constructor-mismatch tuple Value Context)
  "map" Pattern [ev-map Pairs] Context -> (st.match-map-pattern (sr.array (sr.get Pattern "entries")) Pairs Context)
  "map" _ Value Context -> (sr.constructor-mismatch map Value Context)
  "bitstring" Pattern [ev-bitstring Bytes LastBits] _ ->
    (if (and (= Bytes (st.bitstring-bytes (sr.array (sr.get Pattern "bytes"))))
             (= LastBits (sr.integer (sr.get Pattern "last_bits"))))
      [matched []] no)
  "bitstring" _ Value Context -> (sr.constructor-mismatch bitstring Value Context)
  "bitstring_pattern" Pattern Value Context -> (st.match-bitstring-pattern Pattern Value Context)
  "cons" Pattern [ev-cons Head Tail] Context ->
    (sr.combine-match (st.match-pattern (sr.get Pattern "head") Head Context)
                      (st.match-pattern (sr.get Pattern "tail") Tail Context))
  "cons" _ Value Context -> (sr.constructor-mismatch cons Value Context)
  "var" Pattern Value Context -> (sr.match-kind "var" Pattern Value Context)
  "integer" Pattern Value Context -> (sr.match-kind "integer" Pattern Value Context)
  "atom" Pattern Value Context -> (sr.match-kind "atom" Pattern Value Context)
  "nil" Pattern Value Context -> (sr.match-kind "nil" Pattern Value Context)
  _ _ _ _ -> unknown)

(define st.match-pattern
  Pattern Value Context -> (st.match-kind (sr.get Pattern "kind") Pattern Value Context))
(define st.match-patterns
  [] [] _ -> [matched []]
  [Pattern | Patterns] [Value | Values] Context ->
    (sr.combine-match (st.match-pattern Pattern Value Context)
                      (st.match-patterns Patterns Values Context))
  _ _ _ -> (sr.fail "case arity mismatch during term pattern matching"))

(define st.alias-match
  Alias [matched Bindings] Value -> [matched [[Alias Value] | Bindings]]
  _ no _ -> no
  _ unknown _ -> unknown)

(define st.match-map-pattern
  [] _ _ -> [matched []]
  [Entry | More] Pairs Context ->
    (let Fields (sr.fields! Entry ["key" "value" "span"])
         ValuePat (sr.get Entry "value")
         Key (sr.eval-value (sr.get Entry "key") (st.pattern-size-env Context))
         Found (st.map-find Key Pairs Context)
      (st.map-match-found Found ValuePat More Pairs Context))
  _ _ _ -> unknown)

(define st.map-find
  _ [] _ -> absent
  Key [[K V] | More] Context ->
    (let E (st.equal Key K Context true)
      (if (= E yes) [found V] (if (= E unknown) unknown (st.map-find Key More Context)))))

(define st.map-match-found
  absent _ _ _ _ -> no
  unknown _ _ _ _ -> unknown
  [found Value] Pattern More Pairs Context ->
    (sr.combine-match (st.match-pattern Pattern Value Context)
      (st.match-map-pattern More Pairs Context)))

(define st.builtin?
  "Erlang.erlang" "phash2" 1 -> true
  "Erlang.erlang" "phash2" 2 -> true
  "Erlang.erlang" "fun_info_mfa" 1 -> true
  "Erlang.erlang" "error" 2 -> true
  "Erlang.erlang" "error" 3 -> true
  "Erlang.erlang" "raise" 3 -> true
  "Erlang.erlang" "throw" 1 -> true
  "Erlang.erlang" "exit" 1 -> true
  "Erlang.erlang" "is_function" 1 -> true
  "Erlang.erlang" "is_function" 2 -> true
  "Erlang.erlang" "tuple_size" 1 -> true
  "Erlang.erlang" "size" 1 -> true
  "Erlang.erlang" "integer_to_binary" 1 -> true
  "Erlang.erlang" "binary_to_integer" 1 -> true
  "Erlang.erlang" "binary_to_float" 1 -> true
  "Erlang.erlang" "float_to_binary" 2 -> true
  "Erlang.erlang" "iolist_to_binary" 1 -> true
  "Erlang.erlang" "atom_to_binary" 1 -> true
  "Erlang.erlang" "atom_to_binary" 2 -> true
  "Erlang.erlang" "binary_to_atom" 1 -> true
  "Erlang.erlang" "binary_to_atom" 2 -> true
  "Erlang.erlang" "binary_part" 2 -> true
  "Erlang.erlang" "binary_part" 3 -> true
  "Erlang.erlang" "tuple_to_list" 1 -> true
  "Erlang.erlang" "make_tuple" 2 -> true
  "Erlang.erlang" "element" 2 -> true
  "Erlang.erlang" "setelement" 3 -> true
  "Erlang.erlang" "map_size" 1 -> true
  "Erlang.erlang" "map_get" 2 -> true
  "Erlang.erlang" "is_map_key" 2 -> true
  "Erlang.erlang" "is_port" 1 -> true
  "Erlang.erlang" "is_pid" 1 -> true
  "Erlang.erlang" "is_reference" 1 -> true
  "Erlang.erlang" "node" 0 -> true
  "Erlang.erlang" "node" 1 -> true
  "Erlang.erlang" "is_integer" 3 -> true
  "Erlang.erlang" "is_tuple" 1 -> true
  "Erlang.erlang" "is_atom" 1 -> true
  "Erlang.erlang" "is_list" 1 -> true
  "Erlang.erlang" "is_map" 1 -> true
  "Erlang.erlang" "is_boolean" 1 -> true
  "Erlang.erlang" "is_number" 1 -> true
  "Erlang.erlang" "is_float" 1 -> true
  "Erlang.erlang" "hd" 1 -> true
  "Erlang.erlang" "tl" 1 -> true
  "Erlang.erlang" "length" 1 -> true
  "Erlang.erlang" "++" 2 -> true
  "Erlang.erlang" "--" 2 -> true
  "Erlang.elixir_erl_pass" "no_parens_remote" 2 -> true
  "Erlang.elixir_erl_pass" "parens_map_field" 2 -> true
  "Erlang.math" "floor" 1 -> true
  "Erlang.math" "ceil" 1 -> true
  "Erlang.binary" "encode_unsigned" 1 -> true
  "Erlang.binary" "last" 1 -> true
  "Erlang.binary" "match" 2 -> true
  "Erlang.binary" "match" 3 -> true
  "Erlang.binary" "split" 2 -> true
  "Erlang.binary" "split" 3 -> true
  "Erlang.lists" "reverse" 2 -> true
  "Erlang.lists" "member" 2 -> true
  "Erlang.lists" "keyfind" 3 -> true
  "Erlang.lists" "keymember" 3 -> true
  "Erlang.sets" "new" 1 -> true
  "Erlang.sets" "from_list" 2 -> true
  "Erlang.sets" "size" 1 -> true
  "Erlang.sets" "is_element" 2 -> true
  "Erlang.sets" "is_subset" 2 -> true
  "Erlang.sets" "union" 2 -> true
  "Erlang.sets" "intersection" 2 -> true
  "Erlang.sets" "subtract" 2 -> true
  "Erlang.erts_internal" "mc_iterator" 1 -> true
  "Erlang.erts_internal" "mc_refill" 1 -> true
  "Erlang.maps" "keys" 1 -> true
  "Erlang.maps" "values" 1 -> true
  "Erlang.maps" "to_list" 1 -> true
  "Erlang.maps" "iterator" 1 -> true
  "Erlang.maps" "next" 1 -> true
  "Erlang.maps" "new" 0 -> true
  "Erlang.maps" "update" 3 -> true
  "Erlang.maps" "take" 2 -> true
  "Erlang.maps" "merge" 2 -> true
  "Erlang.maps" "get" 2 -> true
  "Erlang.maps" "find" 2 -> true
  "Erlang.maps" "is_key" 2 -> true
  "Erlang.maps" "put" 3 -> true
  "Erlang.maps" "remove" 2 -> true
  "Erlang.maps" "from_keys" 2 -> true
  "Erlang.maps" "from_list" 1 -> true
  "Erlang.maps" "fold" 3 -> true
  "Erlang.maps" "filter" 2 -> true
  "Erlang.maps" "intersect_with" 3 -> true
  "Erlang.maps" "merge_with" 3 -> true
  _ _ _ -> false)

(define st.builtin
  "Erlang.erlang" "phash2" [Value] Context -> (sh.phash Value [ev-int "134217728"] Context)
  "Erlang.erlang" "phash2" [Value Range] Context -> (sh.phash Value Range Context)
  "Erlang.erlang" "fun_info_mfa" [[ev-function _ Module Name Arity _]] _ ->
    [ok [ev-tuple [[ev-atom Module] [ev-atom Name] [ev-int Arity]]]]
  "Erlang.erlang" "fun_info_mfa" [Value] Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic function identity is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "error" [Reason _] _ -> [error "error" Reason]
  "Erlang.erlang" "error" [Reason _ _] _ -> [error "error" Reason]
  "Erlang.erlang" "throw" [Reason] _ -> [error "throw" Reason]
  "Erlang.erlang" "exit" [Reason] _ -> [error "exit" Reason]
  "Erlang.erlang" "raise" [Class Reason Trace] Context ->
    (st.raise-with-trace Class Reason Trace Context)
  "Erlang.erlang" "is_function" [Value] Context -> (st.is-function1 Value Context)
  "Erlang.erlang" "is_function" [Value Arity] Context ->
    (st.is-function2 Value Arity Context)
  \\ OTP lowers maps:get/2 and maps:is_key/2 to these guard BIFs. Their
  \\ definitions in Guards.lean have the same exact-key/error semantics.
  "Erlang.erlang" "map_get" Args Context -> (st.builtin "Erlang.maps" "get" Args Context)
  "Erlang.erlang" "is_map_key" Args Context -> (st.builtin "Erlang.maps" "is_key" Args Context)
  "Erlang.erlang" "is_port" [V] Context -> (st.known-shape-bool V port Context)
  "Erlang.erlang" "is_pid" [V] Context -> (st.known-shape-bool V pid Context)
  "Erlang.erlang" "is_reference" [V] Context -> (st.known-shape-bool V reference Context)
  "Erlang.erlang" "node" [] _ -> [ok [ev-atom "nonode@nohost"]]
  "Erlang.erlang" "node" [[ev-pid _]] _ -> [ok [ev-atom "nonode@nohost"]]
  "Erlang.erlang" "node" [[ev-reference _]] _ -> [ok [ev-atom "nonode@nohost"]]
  "Erlang.erlang" "node" [V] Context ->
    (if (st.undecided-shape? V Context) [blocked "symbolic node argument is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "is_integer" [Value Lower Upper] Context ->
    (st.integer-within Value Lower Upper Context)
  "Erlang.erlang" "is_tuple" [V] Context -> (st.known-shape-bool V tuple Context)
  "Erlang.erlang" "is_map" [V] Context -> (st.known-shape-bool V map Context)
  "Erlang.erlang" "is_atom" [V] Context -> (st.known-shape-bool V atom Context)
  "Erlang.erlang" "is_boolean" [[ev-atom "true"]] _ -> [ok [ev-atom "true"]]
  "Erlang.erlang" "is_boolean" [[ev-atom "false"]] _ -> [ok [ev-atom "true"]]
  "Erlang.erlang" "is_boolean" [V] Context -> (st.known-shape-bool V boolean Context)
  "Erlang.erlang" "is_list" [[ev-nil]] _ -> [ok [ev-atom "true"]]
  "Erlang.erlang" "is_list" [[ev-cons _ _]] _ -> [ok [ev-atom "true"]]
  "Erlang.erlang" "is_list" [[ev-var Name]] Context -> (st.symbolic-is-list Name Context)
  "Erlang.erlang" "is_list" [_] _ -> [ok [ev-atom "false"]]
  "Erlang.erlang" "is_float" [V] Context -> (sr.truth-result (sr.float-status V Context))
  "Erlang.erlang" "is_number" [V] Context ->
    (st.number-shape (sr.shape-in-context V Context))
  "Erlang.erlang" "hd" [[ev-cons Head _]] _ -> [ok Head]
  "Erlang.erlang" "hd" [[ev-var Name]] Context ->
    (st.symbolic-list-error Name Context "symbolic list head is undecided")
  "Erlang.erlang" "hd" [_] _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.erlang" "tl" [[ev-cons _ Tail]] _ -> [ok Tail]
  "Erlang.erlang" "tl" [[ev-var Name]] Context ->
    (st.symbolic-list-error Name Context "symbolic list tail is undecided")
  "Erlang.erlang" "tl" [_] _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.erlang" "length" [V] Context -> (st.list-length V Context)
  "Erlang.erlang" "++" [Left Right] Context -> (st.list-append Left Right Context)
  "Erlang.erlang" "--" [Left Right] Context -> (st.list-subtract Left Right Context)
  "Erlang.erlang" "tuple_to_list" [[ev-tuple Items]] _ -> [ok (st.items-list Items)]
  "Erlang.erlang" "tuple_to_list" [[ev-var Name]] Context ->
    (if (= (sr.refinement Name Context) integer) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic tuple conversion is undecided"])
  "Erlang.erlang" "tuple_to_list" [_] _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.erlang" "make_tuple" [Size Value] Context -> (st.make-tuple Size Value Context)
  "Erlang.erlang" "iolist_to_binary" [Value] Context ->
    (st.iodata-bytes [[Value false]] [] Context)
  "Erlang.erlang" "integer_to_binary" [[ev-int Digits]] _ ->
    (st.byte-string (st.string-codes Digits))
  "Erlang.erlang" "integer_to_binary" [Value] Context ->
    (if (= (sr.integer-status Value Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic integer conversion is undecided"])
  "Erlang.erlang" "binary_to_integer" [[ev-bitstring Bytes "0"]] _ ->
    (st.binary-to-integer Bytes)
  "Erlang.erlang" "binary_to_integer" [Value] Context ->
    (if (and (= (sr.shape Value) unknown) (not (= (sr.integer-status Value Context) yes)))
      [blocked "symbolic binary conversion is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "binary_to_float" [[ev-bitstring Bytes "0"]] _ ->
    (if (> (length Bytes) 4096) [blocked "float text exceeds the Shen resource budget"]
      (st.binary-to-float Bytes))
  "Erlang.erlang" "binary_to_float" [Value] Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic binary conversion is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "float_to_binary" [[ev-float Sign Exponent Fraction] Options] Context ->
    (st.float-binary-format (st.float-option-status Options [scientific 20] false Context)
                            Sign Exponent Fraction)
  "Erlang.erlang" "float_to_binary" [Value _] Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic float conversion is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "atom_to_binary" [Atom] Context ->
    (st.atom-to-binary Atom [ev-atom "utf8"] Context)
  "Erlang.erlang" "atom_to_binary" [Atom Encoding] Context ->
    (st.atom-to-binary Atom Encoding Context)
  "Erlang.erlang" "binary_to_atom" [Binary] Context ->
    (st.binary-to-atom Binary [ev-atom "utf8"] Context)
  "Erlang.erlang" "binary_to_atom" [Binary Encoding] Context ->
    (st.binary-to-atom Binary Encoding Context)
  "Erlang.erlang" "binary_part" [Bin [ev-tuple [Position Length]]] Context ->
    (st.binary-part Bin Position Length Context)
  "Erlang.erlang" "binary_part" [_ Range] Context ->
    (if (and (= (sr.shape Range) unknown) (not (= (sr.integer-status Range Context) yes)))
      [blocked "symbolic binary range is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "binary_part" [Bin Position Length] Context ->
    (st.binary-part Bin Position Length Context)
  "Erlang.erlang" "size" [[ev-tuple Items]] _ ->
    [ok [ev-int (st.count-decimal (length Items) "0")]]
  "Erlang.erlang" "size" [[ev-var [radix-tuple-update _ Items _]]] _ ->
    [ok [ev-int (st.count-decimal (length Items) "0")]]
  "Erlang.erlang" "size" [[ev-bitstring Bytes LastBits]] _ ->
    (let Complete (if (= LastBits "0") (length Bytes) (- (length Bytes) 1))
      [ok [ev-int (st.count-decimal Complete "0")]])
  "Erlang.erlang" "size" [[ev-var Name]] Context ->
    (sr.builtin "byte_size" [[ev-var Name]] Context)
    where (= (sr.bitstring-status [ev-var Name] Context true) yes)
  "Erlang.erlang" "size" [Value] Context ->
    (if (and (= (sr.shape Value) unknown)
             (not (= (sr.integer-status Value Context) yes)))
      [blocked "symbolic size operand is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.erlang" "tuple_size" [[ev-tuple Items]] _ -> [ok [ev-int (st.count-decimal (length Items) "0")]]
  "Erlang.erlang" "tuple_size" [[ev-var [radix-tuple-update _ Items _]]] _ ->
    [ok [ev-int (st.count-decimal (length Items) "0")]]
  "Erlang.erlang" "tuple_size" [[ev-var _]] _ -> [blocked "symbolic tuple size is undecided"]
  "Erlang.erlang" "tuple_size" [_] _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.erlang" "map_size" [[ev-map Pairs]] _ -> (st.map-size-result Pairs)
  "Erlang.erlang" "map_size" [[ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.erlang" "map_size" [Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.erlang" "element" [[ev-int Index] [ev-tuple Items]] _ -> (st.tuple-at Index Items)
  "Erlang.erlang" "element" [Index [ev-var [radix-tuple-update Index _ Value]]] _ -> [ok Value]
  "Erlang.erlang" "element" [[ev-int Index] [ev-var [radix-tuple-update Written Items _]]] Context ->
    (st.tuple-at Index Items)
    where (= (sr.equal [ev-int Index] Written Context true) no)
  "Erlang.erlang" "element" [[ev-var _] _] _ -> [blocked "symbolic element index is undecided"]
  "Erlang.erlang" "element" [[ev-add _ _] _] _ -> [blocked "symbolic element index is undecided"]
  "Erlang.erlang" "element" [[ev-int _] [ev-var _]] _ -> [blocked "symbolic element tuple is undecided"]
  "Erlang.erlang" "element" [[ev-int _] [ev-add _ _]] _ -> [blocked "symbolic element tuple is undecided"]
  "Erlang.erlang" "setelement" [[ev-int Index] [ev-tuple Items] Value] _ -> (st.tuple-set Index Value Items)
  "Erlang.erlang" "setelement" [[ev-add [ev-var [integer-band15 Digit]] [ev-int "1"]] [ev-tuple Items] Value] _ ->
    [ok [ev-var [radix-tuple-update [ev-add [ev-var [integer-band15 Digit]] [ev-int "1"]] Items Value]]]
    where (not (< (length Items) 16))
  "Erlang.erlang" "setelement" [[ev-var _] _ _] _ -> [blocked "symbolic setelement index is undecided"]
  "Erlang.erlang" "setelement" [[ev-add _ _] _ _] _ -> [blocked "symbolic setelement index is undecided"]
  "Erlang.erlang" "setelement" [_ [ev-var _] _] _ -> [blocked "symbolic setelement tuple is undecided"]
  "Erlang.erlang" "setelement" [_ [ev-add _ _] _] _ -> [blocked "symbolic setelement tuple is undecided"]
  "Erlang.erlang" "setelement" _ _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.erlang" "element" _ _ -> [error "error" [ev-atom "badarg"]]
  "Erlang.elixir_erl_pass" "no_parens_remote" [[ev-map Pairs] Key] _ ->
    (st.elixir-field-error [[ev-atom "badkey"] Key [ev-map Pairs]])
  "Erlang.elixir_erl_pass" "no_parens_remote" [Value _] Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic Elixir field receiver is undecided"]
      (st.elixir-field-error [[ev-atom "badmap"] Value]))
  "Erlang.elixir_erl_pass" "parens_map_field" [_ Value] _ -> [ok Value]
  "Erlang.math" "floor" [Value] _ -> (sn.math-round "floor" Value)
  "Erlang.math" "ceil" [Value] _ -> (sn.math-round "ceil" Value)
  "Erlang.binary" "encode_unsigned" [[ev-int Digits]] _ ->
    (let N (sn.canonical Digits)
      (if (= (sn.sign N) "-") [error "error" [ev-atom "badarg"]]
        [ok [ev-bitstring (st.unsigned-bytes N []) "0"]]))
  "Erlang.binary" "encode_unsigned" [Value] Context ->
    (if (= (sr.integer-status Value Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic binary integer is undecided"])
  "Erlang.binary" "last" [[ev-bitstring Bytes "0"]] _ -> (st.last-byte Bytes)
  "Erlang.binary" "last" [Value] Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic binary input is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.binary" "match" [Subject Pattern] Context ->
    (st.binary-search Subject Pattern [ev-nil] match Context)
  "Erlang.binary" "match" [Subject Pattern Options] Context ->
    (st.binary-search Subject Pattern Options match Context)
  "Erlang.binary" "split" [Subject Pattern] Context ->
    (st.binary-search Subject Pattern [ev-nil] split Context)
  "Erlang.binary" "split" [Subject Pattern Options] Context ->
    (st.binary-search Subject Pattern Options split Context)
  "Erlang.lists" "reverse" [List Tail] Context -> (st.reverse-list List Tail Context)
  "Erlang.lists" "member" [Item List] Context -> (st.list-member Item List Context)
  "Erlang.lists" "keyfind" [Key Position List] Context ->
    (st.list-key-search Key Position List Context find)
  "Erlang.lists" "keymember" [Key Position List] Context ->
    (st.list-key-search Key Position List Context member)
  "Erlang.sets" "new" [Options] Context ->
    (if (st.explicit-version-two-set? Options Context)
      [ok [ev-map []]]
      [blocked "set representation or options are unsupported"])
  "Erlang.sets" "from_list" [List Options] Context ->
    (if (st.explicit-version-two-set? Options Context)
      (st.map-from-keys List [ev-nil] Context [])
      [blocked "set representation or options are unsupported"])
  "Erlang.sets" "size" [[ev-map Pairs]] _ -> (st.map-size-result Pairs)
  "Erlang.sets" "is_element" [Key [ev-map Pairs]] Context -> (st.map-key-result Key Pairs Context)
  "Erlang.sets" "is_subset" [[ev-map Left] [ev-map Right]] Context ->
    (st.set-subset Left Right Context)
  "Erlang.sets" "union" [[ev-map Left] [ev-map Right]] Context ->
    (st.set-operation union (st.visible Left) (st.visible Right) Context)
  "Erlang.sets" "intersection" [[ev-map Left] [ev-map Right]] Context ->
    (st.set-operation intersection (st.visible Left) (st.visible Right) Context)
  "Erlang.sets" "subtract" [[ev-map Left] [ev-map Right]] Context ->
    (st.set-operation subtract (st.visible Left) (st.visible Right) Context)
  "Erlang.sets" _ _ _ -> [blocked "set representation or options are unsupported"]
  "Erlang.erts_internal" "mc_iterator" [[ev-map Pairs]] Context ->
    (st.map-generator Pairs (st.visible Pairs) Context)
  "Erlang.erts_internal" "mc_iterator" [_] _ ->
    [blocked "map generator input is not a known map"]
  "Erlang.erts_internal" "mc_refill" [_] _ ->
    [blocked "opaque BEAM map iterator refill is unsupported"]
  "Erlang.maps" "keys" [Input] Context -> (st.map-enumerate keys Input Context)
  "Erlang.maps" "values" [Input] Context -> (st.map-enumerate values Input Context)
  "Erlang.maps" "to_list" [Input] Context -> (st.map-enumerate pairs Input Context)
  "Erlang.maps" "new" [] _ -> [ok [ev-map []]]
  "Erlang.maps" "update" [Key Value [ev-map Pairs]] Context ->
    (st.map-update (st.map-find Key Pairs Context) Key Value Pairs)
  "Erlang.maps" "update" [_ _ Input] Context -> (st.map-input-error Input Context)
  "Erlang.maps" "take" [Key [ev-map Pairs]] Context ->
    (st.map-take (st.map-find Key Pairs Context) Key Pairs Context)
  "Erlang.maps" "take" [_ Input] Context -> (st.map-input-error Input Context)
  "Erlang.maps" "merge" [[ev-map Left] [ev-map Right]] _ ->
    [ok [ev-map (append Right Left)]]
  "Erlang.maps" "merge" [[ev-map _] Right] Context -> (st.map-input-error Right Context)
  "Erlang.maps" "merge" [Left _] Context -> (st.map-input-error Left Context)
  "Erlang.maps" "get" [Key [ev-map Pairs]] Context -> (st.map-get Key Pairs Context)
  "Erlang.maps" "get" [_ [ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "get" [_ [ev-add _ _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "get" [Key Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.maps" "find" [Key [ev-map Pairs]] Context -> (st.map-find-result Key Pairs Context)
  "Erlang.maps" "find" [_ [ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "find" [_ [ev-add _ _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "find" [_ Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.maps" "is_key" [Key [ev-map Pairs]] Context -> (st.map-key-result Key Pairs Context)
  "Erlang.maps" "is_key" [_ [ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "is_key" [_ [ev-add _ _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "is_key" [_ Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.maps" "put" [Key Value [ev-map Pairs]] _ -> [ok [ev-map [[Key Value] | Pairs]]]
  "Erlang.maps" "put" [_ _ [ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "put" [_ _ [ev-add _ _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "put" [_ _ Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.maps" "remove" [Key [ev-map Pairs]] Context -> (st.map-remove-result Key Pairs Context)
  "Erlang.maps" "remove" [_ [ev-var _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "remove" [_ [ev-add _ _]] _ -> [blocked "symbolic map input is undecided"]
  "Erlang.maps" "remove" [_ Input] _ -> [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]
  "Erlang.maps" "from_keys" [Keys Value] Context -> (st.map-from-keys Keys Value Context [])
  "Erlang.maps" "from_list" [List] Context -> (st.map-from-list List Context)
  "Erlang.maps" "iterator" [[ev-map _]] _ ->
    [blocked "maps:iterator representation differs between Lean and OTP"]
  "Erlang.maps" "iterator" [Input] Context -> (st.map-input-error Input Context)
  "Erlang.maps" "next" [[ev-atom "none"]] _ -> [ok [ev-atom "none"]]
  "Erlang.maps" "next" [[ev-tuple [Key Value Rest]]] _ -> [ok [ev-tuple [Key Value Rest]]]
  "Erlang.maps" "next" [[ev-nil]] _ -> [blocked "maps:next list iterator differs between Lean and OTP"]
  "Erlang.maps" "next" [[ev-cons _ _]] _ -> [blocked "maps:next list iterator differs between Lean and OTP"]
  "Erlang.maps" "next" [Input] Context ->
    (if (st.undecided-shape? Input Context)
      [blocked "symbolic maps:next iterator is undecided"]
      [error "error" [ev-atom "badarg"]])
  "Erlang.maps" "fold" [_ _ _] _ -> [blocked "maps:fold requires checked source callback dispatch"]
  "Erlang.maps" "filter" [_ _] _ -> [blocked "maps:filter requires checked source callback dispatch"]
  "Erlang.maps" "intersect_with" [_ _ _] _ ->
    [blocked "maps:intersect_with requires checked source callback dispatch"]
  "Erlang.maps" "merge_with" [_ _ _] _ ->
    [blocked "maps:merge_with requires checked source callback dispatch"]
  "Erlang.erlang" _ _ _ -> [blocked "unsupported runtime primitive"]
  "Erlang.maps" _ _ _ -> [blocked "unsupported runtime primitive"]
  _ _ _ _ -> (sr.fail "unsupported module passed to term builtin"))

(define st.raise-with-trace
  [ev-atom Class] Reason Trace Context ->
    (if (element? Class ["error" "throw" "exit"])
      (st.raise-trace-result (st.stacktrace-status Trace Context) Class Reason)
      [ok [ev-atom "badarg"]])
  Class _ Trace Context ->
    (if (and (st.undecided-shape? Class Context)
             (not (= (st.stacktrace-status Trace Context) no)))
      [blocked "symbolic exception class is undecided"]
      [ok [ev-atom "badarg"]]))

(define st.raise-trace-result
  yes Class Reason -> [error Class Reason]
  no _ _ -> [ok [ev-atom "badarg"]]
  _ _ _ -> [blocked "symbolic stacktrace is undecided"])

(define st.stacktrace-status
  [ev-nil] _ -> yes
  [ev-cons Entry Rest] Context ->
    (sr.and-status (st.stacktrace-entry Entry Context) (st.stacktrace-status Rest Context))
  Value Context -> (if (st.undecided-shape? Value Context) unknown no))

(define st.stacktrace-entry
  [ev-tuple [Function _]] Context -> (st.stacktrace-shape Function function Context)
  [ev-tuple [[ev-function _ _ _ _ _] _ Location]] Context ->
    (st.stacktrace-location Location Context)
  [ev-tuple [Module Function _]] Context ->
    (if (st.undecided-shape? Module Context) unknown
      (sr.and-status (st.stacktrace-shape Module atom Context)
                     (st.stacktrace-shape Function atom Context)))
  [ev-tuple [Module Function _ Location]] Context ->
    (sr.and-status (st.stacktrace-shape Module atom Context)
      (sr.and-status (st.stacktrace-shape Function atom Context)
                     (st.stacktrace-location Location Context)))
  Value Context -> (if (st.undecided-shape? Value Context) unknown no))

(define st.stacktrace-location
  [ev-nil] _ -> yes
  [ev-cons _ _] _ -> yes
  Value Context -> (if (st.undecided-shape? Value Context) unknown no))

(define st.stacktrace-shape
  Value Shape Context ->
    (if (= (sr.shape Value) Shape) yes
      (if (st.undecided-shape? Value Context) unknown no)))

(define st.integer-within
  [ev-int Value] [ev-int Lower] [ev-int Upper] _ ->
    [ok [ev-atom (if (and (not (= (sn.compare-int Value Lower) lt))
                         (not (= (sn.compare-int Value Upper) gt))) "true" "false")]]
  Value [ev-int Lower] [ev-int Upper] Context ->
    (if (or (= (sn.compare-int Lower Upper) gt) (= (sr.integer-status Value Context) no))
      [ok [ev-atom "false"]]
      (if (= (sr.integer-status Value Context) yes)
        (let Low (sn.integer-expression-cut Value Lower Context)
             High (sn.integer-expression-cut Value (sn.add-signed Upper "1") Context)
          (cond
            ((or (= Low below) (= High at-least)) [ok [ev-atom "false"]])
            ((and (= Low at-least) (= High below)) [ok [ev-atom "true"]])
            (true [blocked "symbolic bounded integer test is undecided"])))
        [blocked "symbolic bounded integer test is undecided"]))
  Value Lower Upper Context ->
    (let Bounds (sr.and-status (sr.integer-status Lower Context) (sr.integer-status Upper Context))
      (if (= Bounds no) [error "error" [ev-atom "badarg"]]
        (if (and (= Bounds yes) (= (sr.integer-status Value Context) no))
          [ok [ev-atom "false"]]
          [blocked "symbolic bounded integer test is undecided"]))))

(define st.is-function1
  [ev-function _ _ _ _ _] _ -> [ok [ev-atom "true"]]
  Value Context ->
    (if (not (= (sr.shape-in-context Value Context) unknown))
      [ok [ev-atom "false"]]
      [blocked "symbolic function predicate is undecided"]))

(define st.is-function2
  _ [ev-var _] _ -> [blocked "symbolic function arity is undecided"]
  _ [ev-add _ _] _ -> [blocked "symbolic function arity is undecided"]
  Value [ev-int Arity] Context ->
    (let Exact (sr.canonical-int Arity)
      (if (sr.digits? Exact) (st.is-function2-valid Value Exact Context)
        [error "error" [ev-atom "badarg"]]))
  _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.is-function2-valid
  [ev-function _ _ _ Arity _] Arity _ -> [ok [ev-atom "true"]]
  [ev-function _ _ _ _ _] _ _ -> [ok [ev-atom "false"]]
  Value _ Context -> (st.is-function1 Value Context))

(define st.elixir-field-error
  Reason -> [ok [ev-tuple [[ev-atom "error"] [ev-tuple Reason]]]])

(define st.unsigned-bytes
  Digits Bytes ->
    (let QR (sn.div-mag Digits "256")
         More [(hd (tl QR)) | Bytes]
      (if (= (hd QR) "0") More (st.unsigned-bytes (hd QR) More))))

(define st.last-byte
  [] -> [error "error" [ev-atom "badarg"]]
  [Byte] -> [ok [ev-int Byte]]
  [_ | More] -> (st.last-byte More))

(define st.iodata-bytes
  [] Reversed _ -> [ok [ev-bitstring (sn.rev Reversed []) "0"]]
  [[[ev-nil] _] | More] Reversed Context ->
    (st.iodata-bytes More Reversed Context)
  [[[ev-bitstring Bytes "0"] _] | More] Reversed Context ->
    (st.iodata-bytes More (sn.rev Bytes Reversed) Context)
  [[[ev-cons Head Tail] _] | More] Reversed Context ->
    (st.iodata-bytes [[Head true] [Tail false] | More] Reversed Context)
  [[[ev-int Byte] true] | More] Reversed Context ->
    (if (or (= (sn.sign Byte) "-") (= (sn.mag-compare Byte "255") gt))
      [error "error" [ev-atom "badarg"]]
      (st.iodata-bytes More [Byte | Reversed] Context))
  [[[ev-add _ _] true] | _] _ _ -> [blocked "symbolic iodata byte is undecided"]
  [[[ev-var Name] IsElement] | _] _ Context ->
    (if (and (not IsElement) (= (sr.refinement Name Context) integer))
      [error "error" [ev-atom "badarg"]]
      [blocked "symbolic iodata shape is undecided"])
  _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.binary-to-integer
  ["43" | Bytes] -> (st.decimal-bytes Bytes "")
  ["45" | Bytes] -> (st.decimal-bytes Bytes "-")
  Bytes -> (st.decimal-bytes Bytes ""))

(define st.decimal-bytes
  [] _ -> [error "error" [ev-atom "badarg"]]
  Bytes Sign ->
    (let Digits (st.decimal-byte-string Bytes)
      (if (= Digits invalid) [error "error" [ev-atom "badarg"]]
        [ok [ev-int (sr.canonical-int (cn Sign Digits))]])))

(define st.decimal-byte-string
  [] -> ""
  [Byte | More] ->
    (let Code (sn.small-from-mag Byte)
      (if (and (>= Code 48) (<= Code 57))
        (st.prepend-decimal-byte Code (st.decimal-byte-string More))
        invalid)))
(define st.prepend-decimal-byte
  _ invalid -> invalid
  Code More -> (cn (n->string Code) More))

(define st.binary-to-float
  ["43" | Bytes] -> (st.float-integer-part (st.scan-decimal-bytes Bytes []) jfalse)
  ["45" | Bytes] -> (st.float-integer-part (st.scan-decimal-bytes Bytes []) jtrue)
  Bytes -> (st.float-integer-part (st.scan-decimal-bytes Bytes []) jfalse))

(define st.scan-decimal-bytes
  [Byte | More] Acc ->
    (let Code (sn.small-from-mag Byte)
      (if (and (>= Code 48) (<= Code 57))
        (st.scan-decimal-bytes More [Code | Acc])
        [digits (sn.rev Acc []) [Byte | More]]))
  [] Acc -> [digits (sn.rev Acc []) []])

(define st.float-integer-part
  [digits [First | Digits] ["46" | More]] Sign ->
    (st.float-fraction-part (st.scan-decimal-bytes More []) Sign [First | Digits])
  _ _ -> [error "error" [ev-atom "badarg"]])

(define st.float-fraction-part
  [digits [First | Digits] Remaining] Sign Whole ->
    (let Fraction [First | Digits]
         Mantissa (sn.zeroes (lj.bytes-string (append Whole Fraction)))
      (st.float-with-exponent Sign Mantissa (sn.small-decimal (length Fraction)) Remaining))
  _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.float-with-exponent
  Sign Mantissa Scale [] -> (sn.decimal-to-float Sign Mantissa (sn.negate Scale))
  Sign Mantissa Scale [Marker | More] ->
    (if (or (= Marker "101") (= Marker "69"))
      (st.float-exponent-result (st.binary-to-integer More) Sign Mantissa Scale)
      [error "error" [ev-atom "badarg"]]))

(define st.float-exponent-result
  [ok [ev-int Exponent]] Sign Mantissa Scale ->
    (sn.decimal-to-float Sign Mantissa (sn.add-signed Exponent (sn.negate Scale)))
  Failure _ _ _ -> Failure)

\\ OTP 27 parses the whole list before applying the last format. Numeric
\\ precision is validated by the formatter only when its mode is selected.
(define st.float-option-status
  [ev-nil] Format Compact _ -> (st.float-final-format Format Compact)
  [ev-cons Option More] Format Compact Context ->
    (let Kind (st.float-option-kind Option Context)
      (if (or (= Kind invalid) (= Kind unknown)) Kind
        (if (= Kind compact) (st.float-option-status More Format true Context)
          (st.float-option-status More Kind Compact Context))))
  Options _ _ Context ->
    (if (st.undecided-shape? Options Context) unknown invalid))
(define st.float-final-format
  [precision Mode Digits] Compact ->
    (st.float-precision-format Mode (st.float-precision-int Digits) Compact)
  Format _ -> Format)
(define st.float-precision-int
  Digits -> (st.float-precision-wrap (sn.divide Digits "4294967296" true)))
(define st.float-precision-wrap
  [ok [ev-int Digits]] ->
    (if (= (sn.compare-int Digits "2147483647") gt)
      (sn.add-signed Digits "-4294967296")
      (if (= (sn.compare-int Digits "-2147483648") lt)
        (sn.add-signed Digits "4294967296") Digits)))
(define st.float-precision-format
  fixed Digits Compact ->
    (if (or (= (sn.compare-int Digits "0") lt)
            (= (sn.compare-int Digits "253") gt)) invalid
      [fixed (sn.small-from-mag Digits) Compact])
  scientific Digits _ ->
    (if (= (sn.compare-int Digits "249") gt) invalid
      [scientific (if (= (sn.compare-int Digits "0") lt) 6 (sn.small-from-mag Digits))]))
(define st.float-precision
  [ev-int Digits] Mode _ ->
    (if (or (= (sn.compare-int Digits "-576460752303423488") lt)
            (= (sn.compare-int Digits "576460752303423487") gt)) invalid
      [precision Mode Digits])
  Value _ Context ->
    (if (= (sr.integer-status Value Context) no) invalid unknown))
(define st.float-option-kind
  [ev-atom "short"] _ -> short
  [ev-atom "compact"] _ -> compact
  [ev-tuple [[ev-atom "decimals"] Value]] Context -> (st.float-precision Value fixed Context)
  [ev-tuple [[ev-atom "scientific"] Value]] Context -> (st.float-precision Value scientific Context)
  [ev-var _] _ -> unknown
  _ _ -> invalid)

(define st.float-binary-format
  short Sign Exponent Fraction -> (st.float-to-binary-short Sign Exponent Fraction)
  [scientific Precision] Sign Exponent Fraction ->
    (st.float-scientific Sign Exponent Fraction Precision)
  [fixed Precision Compact] Sign Exponent Fraction ->
    (st.float-fixed Sign Exponent Fraction Precision Compact)
  invalid _ _ _ -> [error "error" [ev-atom "badarg"]]
  _ _ _ _ -> [blocked "float_to_binary options are symbolic"])

\\ OTP uses binary64 multiplication and half-away rounding on its fast
\\ path. Larger magnitudes and precision use printf's ties-to-even rounding.
(define st.float-fixed
  Sign Exponent Fraction Precision Compact ->
    (let Fast (and (< Precision 19)
                    (or (= (sn.compare-int Exponent "1076") lt)
                        (and (= Exponent "1076") (= Fraction "0"))))
         Digits (if Fast (st.float-fixed-fast Exponent Fraction Precision)
                   (st.float-fixed-exact Exponent Fraction Precision))
         Signed (if (= Sign jtrue) "-" "")
         Fixed (st.float-fixed-digits Digits Precision)
      (if (>= (+ (length (sn.chars Signed)) (length (sn.chars Fixed))) 256)
        [error "error" [ev-atom "badarg"]]
        (let Text (if (and Compact (or (> Precision 0) (not Fast)))
                       (st.float-fixed-compact Fixed) Fixed)
          (st.byte-string (st.string-codes (cn Signed Text)))))))
(define st.float-fixed-fast
  Exponent Fraction 0 -> (st.float-integer-result (sn.round-float "round" jfalse Exponent Fraction))
  Exponent Fraction Precision ->
    (let Whole (st.float-integer-result (sn.round-float "floor" jfalse Exponent Fraction))
         Factor (cn "1" (st.short-zeroes Precision))
         Remainder (hd (tl (sn.float-arithmetic "-" [ev-float jfalse Exponent Fraction] [ev-int Whole])))
         Product (sn.float-arithmetic "*" Remainder [ev-int Factor])
         Rounded (st.float-rounded-product Product)
      (sn.add-mag (sn.multiply-mag Whole Factor) Rounded)))
(define st.float-rounded-product
  [ok [ev-float Sign Exponent Fraction]] ->
    (st.float-integer-result (sn.round-float "round" Sign Exponent Fraction)))
(define st.float-integer-result
  [ok [ev-int Digits]] -> Digits)
(define st.float-fixed-exact
  "0" "0" _ -> "0"
  Exponent Fraction Precision ->
    (let Exact (st.short-exact (sn.float-dyadic jfalse Exponent Fraction))
         Shift (- 0 Precision)
         Scaled (st.short-scaled (hd Exact) (hd (tl Exact)) Shift)
         Lower (hd Scaled)
      (hd (st.short-nearest Lower (sn.add-mag Lower "1") (hd (tl Scaled))
                            (hd (tl (tl Scaled))) Shift))))
(define st.float-fixed-digits
  Digits 0 -> Digits
  Digits Precision ->
    (let Width (length (sn.chars Digits))
         Padded (if (<= Width Precision) (cn (st.short-zeroes (+ (- Precision Width) 1)) Digits)
                   Digits)
         Point (- (length (sn.chars Padded)) Precision)
      (cn (st.short-take Point Padded) (cn "." (st.short-drop Point Padded)))))
(define st.float-fixed-compact
  Text -> (st.float-fixed-trim (reverse (sn.chars Text))))
(define st.float-fixed-trim
  ["0" | More] -> (st.float-fixed-trim More)
  ["." | More] -> (sn.str-chars (reverse ["0" "." | More]))
  Reversed -> (sn.str-chars (reverse Reversed)))

(define st.float-scientific
  Sign "0" "0" Precision ->
    (st.float-scientific-text Sign (cn "0" (st.short-zeroes Precision)) 0 Precision)
  Sign Exponent Fraction Precision ->
    (let Exact (st.short-exact (sn.float-dyadic jfalse Exponent Fraction))
         Digits (hd Exact)
         Scale (hd (tl Exact))
         DecimalExponent (+ (- (length (sn.chars Digits)) 1) Scale)
         Shift (- DecimalExponent Precision)
         Scaled (st.short-scaled Digits Scale Shift)
         Lower (hd Scaled)
         Remainder (hd (tl Scaled))
         Divisor (hd (tl (tl Scaled)))
         Nearest (hd (st.short-nearest Lower (sn.add-mag Lower "1")
                                        Remainder Divisor Shift))
         Carry (> (length (sn.chars Nearest)) (+ Precision 1))
      (st.float-scientific-text Sign
        (if Carry (st.short-take (+ Precision 1) Nearest) Nearest)
        (if Carry (+ DecimalExponent 1) DecimalExponent) Precision)))
(define st.float-scientific-text
  Sign Digits Exponent Precision ->
    (let SignText (if (= Sign jtrue) "-" "")
         Fraction (if (= Precision 0) "" (cn "." (tlstr Digits)))
         ExponentSign (if (< Exponent 0) "-" "+")
         ExponentMagnitude (if (< Exponent 0) (- 0 Exponent) Exponent)
         ExponentDigits (sn.small-decimal ExponentMagnitude)
         PaddedExponent (if (< ExponentMagnitude 10) (cn "0" ExponentDigits) ExponentDigits)
         Text (cn SignText (cn (pos Digits 0) (cn Fraction (cn "e" (cn ExponentSign PaddedExponent)))))
      (if (< (length (sn.chars Text)) 256) (st.byte-string (st.string-codes Text))
        [error "error" [ev-atom "badarg"]])))

(define st.float-to-binary-short
  Sign "0" "0" -> (st.byte-string (st.string-codes (if (= Sign jtrue) "-0.0" "0.0")))
  Sign Exponent Fraction ->
    (let Dyadic (sn.float-dyadic jfalse Exponent Fraction)
         Exact (st.short-exact Dyadic)
         Digits (hd Exact)
         Scale (hd (tl Exact))
         DecimalExponent (+ (- (length (sn.chars Digits)) 1) Scale)
         Window (st.short-window Dyadic Exponent Fraction)
         Shortest (st.shortest-digits Digits Scale Window DecimalExponent 1)
         Stripped (st.short-strip-zeros (hd Shortest) (hd (tl Shortest)) 20)
         Text (st.short-render (hd Stripped) (hd (tl Stripped)) DecimalExponent
                               (= (sn.compare-int Exponent "1076") lt))
         Signed (cn (if (= Sign jtrue) "-" "") Text)
      (st.byte-string (st.string-codes Signed))))
(define st.short-exact
  [dyadic _ Magnitude Power] ->
    (if (>= Power 0)
      [(sn.left-shift-mag Magnitude Power) 0]
      [(st.pow5-mag Magnitude (- 0 Power)) Power]))
(define st.pow5-mag
  Magnitude 0 -> Magnitude
  Magnitude Count -> (st.pow5-mag (sn.multiply-mag Magnitude "5") (- Count 1)))

\\ Dividing a decimal magnitude by a power of ten splits its digits.
(define st.short-scaled
  Digits Scale Shift ->
    (if (>= Scale Shift)
      [(cn Digits (st.short-zeroes (- Scale Shift))) "0" "1"]
      (let Discard (- Shift Scale)
           Width (length (sn.chars Digits))
           Keep (if (> Width Discard) (- Width Discard) 0)
           Quotient (sn.zeroes (st.short-take Keep Digits))
           Remainder (sn.zeroes (st.short-drop Keep Digits))
           Divisor (cn "1" (st.short-zeroes Discard))
        [Quotient Remainder Divisor])))
(define st.short-zeroes
  0 -> ""
  Count -> (cn "0" (st.short-zeroes (- Count 1))))
\\ Round-to-nearest selects the original float between its two midpoints.
\\ At normal powers of two above the smallest normal, the lower gap halves.
\\ Both ties are included exactly when the original significand is even.
(define st.short-window
  [dyadic _ Magnitude Power] Exponent Fraction ->
    (let QuarterUnits (sn.double-mag (sn.double-mag Magnitude))
         LowerGap (if (and (= Fraction "0") (= (sn.compare-int Exponent "1") gt)) "1" "2")
         Scale (- Power 2)
         Lower (st.short-exact [dyadic jfalse (sn.sub-mag QuarterUnits LowerGap) Scale])
         Upper (st.short-exact [dyadic jfalse (sn.add-mag QuarterUnits "2") Scale])
         Even (= (hd (tl (sn.div-mag Magnitude "2"))) "0")
      [Lower Upper Even]))

(define st.short-roundtrips
  Digits Shift [[Lower LowerScale] [Upper UpperScale] Inclusive] ->
    (let LowerOrder (st.decimal-magnitude-order Digits Shift Lower LowerScale)
         UpperOrder (st.decimal-magnitude-order Digits Shift Upper UpperScale)
      (and (or (= LowerOrder gt) (and Inclusive (= LowerOrder eq)))
           (or (= UpperOrder lt) (and Inclusive (= UpperOrder eq))))))

(define st.decimal-magnitude-order
  Left LeftScale Right RightScale ->
    (if (>= LeftScale RightScale)
      (sn.mag-compare (cn Left (st.short-zeroes (- LeftScale RightScale))) Right)
      (sn.mag-compare Left (cn Right (st.short-zeroes (- RightScale LeftScale))))))
(define st.signed-small-decimal
  Number -> (if (< Number 0) (cn "-" (sn.small-decimal (- 0 Number)))
                 (sn.small-decimal Number)))
(define st.short-nearest
  Lower Upper Remainder Divisor Shift ->
    (let OtherDistance (sn.sub-mag Divisor Remainder)
         Compare (sn.mag-compare Remainder OtherDistance)
      (if (or (= Compare lt)
              (and (= Compare eq) (= (hd (tl (sn.div-mag Lower "2"))) "0")))
        [Lower Shift] [Upper Shift])))
(define st.shortest-digits
  Digits Scale Window DecimalExponent Count ->
    (if (> Count 17) [Digits Scale]
      (let Candidate (st.short-candidate Digits Scale Window DecimalExponent Count)
        (if (= Candidate missing)
          (st.shortest-digits Digits Scale Window DecimalExponent (+ Count 1))
          Candidate))))

(define st.short-candidate
  Digits Scale Window DecimalExponent Count ->
    (let Shift (+ (- DecimalExponent Count) 1)
         Scaled (st.short-scaled Digits Scale Shift)
         Lower (hd Scaled)
         Remainder (hd (tl Scaled))
         Divisor (hd (tl (tl Scaled)))
         Upper (sn.add-mag Lower "1")
         LowerOK (st.short-roundtrips Lower Shift Window)
         UpperOK (st.short-roundtrips Upper Shift Window)
      (if LowerOK
        (if UpperOK (st.short-nearest Lower Upper Remainder Divisor Shift) [Lower Shift])
        (if UpperOK [Upper Shift] missing))))
(define st.short-strip-zeros
  Digits Shift 0 -> [Digits Shift]
  Digits Shift Count ->
    (let QR (sn.div-mag Digits "10")
      (if (and (not (= Digits "0")) (= (hd (tl QR)) "0"))
        (st.short-strip-zeros (hd QR) (+ Shift 1) (- Count 1))
        [Digits Shift])))
(define st.short-render
  Digits Shift DecimalExponent Exact ->
    (let Fixed (st.short-fixed Digits Shift)
         Scientific (st.short-scientific Digits Shift)
      (if (and Exact (<= (length (sn.chars Fixed)) (length (sn.chars Scientific))))
        Fixed Scientific)))
(define st.short-fixed
  Digits Shift ->
    (let Count (length (sn.chars Digits))
         Point (+ Count Shift)
      (if (<= Point 0) (cn "0." (cn (st.short-zeroes (- 0 Point)) Digits))
        (if (< Point Count) (cn (st.short-take Point Digits)
                                 (cn "." (st.short-drop Point Digits)))
          (cn Digits (cn (st.short-zeroes (- Point Count)) ".0"))))))
(define st.short-scientific
  Digits Shift ->
    (let Rest (st.short-drop 1 Digits)
         Mantissa (cn (st.short-take 1 Digits)
                      (cn "." (if (= Rest "") "0" Rest)))
         Exponent (+ (- (length (sn.chars Digits)) 1) Shift)
      (cn Mantissa (cn "e" (st.signed-small-decimal Exponent)))))
(define st.short-take
  0 _ -> ""
  Count Text -> (cn (pos Text 0) (st.short-take (- Count 1) (tlstr Text))))
(define st.short-drop
  0 Text -> Text
  Count Text -> (st.short-drop (- Count 1) (tlstr Text)))

(define st.byte-string
  Bytes -> [ok [ev-bitstring (map (/. Byte (sn.small-decimal Byte)) Bytes) "0"]])

(define st.atom-to-binary
  [ev-atom Name] [ev-atom "utf8"] _ -> (st.byte-string (st.string-codes Name))
  [ev-atom Name] [ev-atom "unicode"] _ -> (st.byte-string (st.string-codes Name))
  [ev-atom Name] [ev-atom "latin1"] _ ->
    (st.atom-binary-latin1 (st.latin1-codes (st.string-codes Name) []))
  Value [ev-atom Encoding] Context ->
    (if (and (element? Encoding ["utf8" "unicode" "latin1"])
             (st.undecided-shape? Value Context))
      [blocked "symbolic atom conversion is undecided"]
      [error "error" [ev-atom "badarg"]])
  Value Encoding Context ->
    (if (and (st.undecided-shape? Encoding Context)
             (or (= (sr.shape Value) atom) (st.undecided-shape? Value Context)))
      [blocked "symbolic atom encoding is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.undecided-shape?
  Value Context ->
    (and (= (sr.shape Value) unknown) (not (= (sr.integer-status Value Context) yes))))

\\ Atom names already passed UTF-8 validation. Only ASCII and the C2/C3
\\ two-byte forms denote codepoints that fit in Latin-1.
(define st.latin1-codes
  [] Acc -> [bytes (reverse Acc)]
  [Lead | More] Acc -> (st.latin1-code Lead More Acc))
(define st.latin1-code
  Lead More Acc -> (st.latin1-codes More [Lead | Acc]) where (< Lead 128)
  Lead [Continuation | More] Acc ->
    (st.latin1-codes More [(+ (* (- Lead 192) 64) (- Continuation 128)) | Acc])
    where (or (= Lead 194) (= Lead 195))
  _ _ _ -> invalid)
(define st.atom-binary-latin1
  [bytes Bytes] -> (st.byte-string Bytes)
  _ -> [error "error" [ev-atom "badarg"]])

(define st.binary-to-atom
  [ev-bitstring Bytes "0"] [ev-atom "latin1"] _ ->
    (if (> (length Bytes) 255) [error "error" [ev-atom "system_limit"]]
      [ok [ev-atom (lj.bytes-string (st.latin1-utf8 Bytes))]])
  [ev-bitstring Bytes "0"] [ev-atom Encoding] _ ->
    (if (element? Encoding ["utf8" "unicode"])
      (if (> (length Bytes) 1020) [error "error" [ev-atom "system_limit"]]
        (let Codes (map (/. Byte (sn.small-from-mag Byte)) Bytes)
          (st.utf8-atom-result (st.utf8-atom-status Codes 255) Codes)))
      [error "error" [ev-atom "badarg"]])
  Binary [ev-atom Encoding] Context ->
    (if (and (element? Encoding ["utf8" "unicode" "latin1"])
             (st.undecided-shape? Binary Context))
      [blocked "symbolic binary operand is undecided"]
      [error "error" [ev-atom "badarg"]])
  Binary Encoding Context ->
    (if (and (st.undecided-shape? Encoding Context)
             (st.possible-binary? Binary Context))
      [blocked "symbolic atom encoding is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.possible-binary?
  [ev-bitstring _ "0"] _ -> true
  Value Context -> (st.undecided-shape? Value Context))

(define st.latin1-utf8
  [] -> []
  [Byte | More] ->
    (let N (sn.small-from-mag Byte)
      (if (< N 128) [N | (st.latin1-utf8 More)]
        (if (< N 192) [194 N | (st.latin1-utf8 More)]
          [195 (- N 64) | (st.latin1-utf8 More)]))))

(define st.utf8-width
  Lead -> (if (< Lead 128) 1 (if (< Lead 224) 2 (if (< Lead 240) 3 4))))

(define st.utf8-atom-status
  [] _ -> valid
  _ 0 -> too-long
  [Lead | More] Limit ->
    (let Width (st.utf8-width Lead)
         Bytes [Lead | More]
      (if (lj.utf8? (st.take-count Width Bytes))
        (st.utf8-atom-status (st.drop-count Width Bytes) (- Limit 1))
        invalid)))

(define st.utf8-atom-result
  valid Bytes -> [ok [ev-atom (lj.bytes-string Bytes)]]
  too-long _ -> [error "error" [ev-atom "system_limit"]]
  _ _ -> [error "error" [ev-atom "badarg"]])

(define st.binary-part
  [ev-bitstring Bytes "0"] [ev-int Position] [ev-int Length] _ ->
    (let End (sn.add-signed Position Length)
      (if (= (sn.sign Length) "-") (st.binary-slice Bytes End Position)
        (st.binary-slice Bytes Position End)))
  [ev-bitstring _ "0"] Position Length Context ->
    (if (or (= (sr.integer-status Position Context) no)
            (= (sr.integer-status Length Context) no))
      [error "error" [ev-atom "badarg"]]
      [blocked "symbolic binary range is undecided"])
  Bin _ _ Context ->
    (if (and (= (sr.shape Bin) unknown) (not (= (sr.integer-status Bin Context) yes)))
      [blocked "symbolic binary operand is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.binary-slice
  Bytes Start Stop ->
    (if (or (= (sn.sign Start) "-")
            (= (sn.compare-int Stop (sn.small-decimal (length Bytes))) gt))
      [error "error" [ev-atom "badarg"]]
      (let A (sn.small-from-mag Start)
           B (sn.small-from-mag Stop)
        [ok [ev-bitstring (st.take-items (st.skip-bytes Bytes A) (- B A)) "0"]])))
(define st.skip-bytes
  Bytes 0 -> Bytes
  [_ | More] Count -> (st.skip-bytes More (- Count 1)))

(define st.binary-search
  [ev-bitstring Bytes "0"] Pattern Options Mode Context ->
    (st.binary-search-patterns (st.binary-patterns Pattern Context) Bytes Options Mode Context)
  Subject _ _ _ Context ->
    (if (st.undecided-shape? Subject Context) [blocked "symbolic binary subject is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.binary-patterns
  [ev-bitstring [Byte | More] "0"] _ -> [patterns [[Byte | More]]]
  [ev-cons Head Tail] Context -> (st.binary-pattern-list [ev-cons Head Tail] Context [])
  [ev-tuple [[ev-atom "bm"] _]] _ -> [blocked "compiled binary patterns are unsupported"]
  [ev-tuple [[ev-atom "ac"] _]] _ -> [blocked "compiled binary patterns are unsupported"]
  Value Context ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic binary pattern is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.binary-pattern-list
  [ev-nil] _ Patterns -> [patterns Patterns]
  [ev-cons [ev-bitstring [Byte | More] "0"] Tail] Context Patterns ->
    (st.binary-pattern-list Tail Context [[Byte | More] | Patterns])
  [ev-cons Head _] Context _ ->
    (if (st.undecided-shape? Head Context) [blocked "symbolic binary pattern is undecided"]
      [error "error" [ev-atom "badarg"]])
  [ev-var Name] Context _ ->
    (st.symbolic-list-error Name Context "symbolic binary pattern list is undecided")
  _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.binary-search-patterns
  [patterns Patterns] Bytes Options Mode Context ->
    (let Size (length Bytes)
         Config (st.binary-options Options Size Mode [options 0 Size false keep] Context)
      (st.binary-search-config Config Patterns Bytes Mode))
  Failure _ _ _ _ -> Failure)

(define st.binary-options
  [ev-nil] _ _ Config _ -> Config
  [ev-cons [ev-tuple [[ev-atom "scope"] Part]] Tail] Size Mode [options _ _ Global Trim] Context ->
    (st.binary-scope-option (st.binary-scope Part Size Context) Tail Size Mode Global Trim Context)
  [ev-cons [ev-atom "global"] Tail] Size split [options Low High _ Trim] Context ->
    (st.binary-options Tail Size split [options Low High true Trim] Context)
  [ev-cons [ev-atom "trim_all"] Tail] Size split [options Low High Global _] Context ->
    (st.binary-options Tail Size split [options Low High Global all] Context)
  [ev-cons [ev-atom "trim"] Tail] Size split [options Low High Global Trim] Context ->
    (st.binary-options Tail Size split [options Low High Global (if (= Trim all) all trailing)] Context)
  [ev-cons Head _] _ _ _ Context ->
    (if (st.undecided-shape? Head Context) [blocked "symbolic binary option is undecided"]
      [error "error" [ev-atom "badarg"]])
  [ev-var Name] _ _ _ Context ->
    (st.symbolic-list-error Name Context "symbolic binary options list is undecided")
  _ _ _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.binary-scope-option
  [range Low High] Tail Size Mode Global Trim Context ->
    (st.binary-options Tail Size Mode [options Low High Global Trim] Context)
  Failure _ _ _ _ _ _ -> Failure)

(define st.binary-scope
  [ev-tuple [[ev-int A] [ev-int Width]]] Size _ ->
    (let B (sn.add-signed A Width)
         Backward (= (sn.sign Width) "-")
         Low (if Backward B A)
         High (if Backward A B)
      (if (or (= (sn.sign Low) "-")
              (= (sn.compare-int High (sn.small-decimal Size)) gt))
        [error "error" [ev-atom "badarg"]]
        [range (sn.small-from-mag Low) (sn.small-from-mag High)]))
  [ev-tuple [Start Width]] _ Context ->
    (if (or (= (sr.integer-status Start Context) no)
            (= (sr.integer-status Width Context) no))
      [error "error" [ev-atom "badarg"]]
      [blocked "symbolic binary scope is undecided"])
  Part _ Context ->
    (if (st.undecided-shape? Part Context) [blocked "symbolic binary scope is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define st.binary-search-config
  [options Low High _ _] Patterns Bytes match ->
    (st.binary-match-result (st.binary-find Patterns (st.skip-bytes Bytes Low) Low High))
  [options Low High Global Trim] Patterns Bytes split ->
    (let Reversed (st.binary-split-parts Patterns Bytes 0 Low High Global [])
      [ok (st.items-list (map (/. Part [ev-bitstring Part "0"])
                              (reverse (st.binary-trim Reversed Trim))))])
  Failure _ _ _ -> Failure)

(define st.binary-match-result
  nomatch -> [ok [ev-atom "nomatch"]]
  [match-at Position Size] ->
    [ok [ev-tuple [[ev-int (sn.small-decimal Position)] [ev-int (sn.small-decimal Size)]]]])

(define st.binary-find
  _ [] _ _ -> nomatch
  Patterns [Byte | More] Offset High ->
    (if (>= Offset High) nomatch
      (let Match (st.binary-longest Patterns [Byte | More] (- High Offset) 0)
        (if (= Match 0) (st.binary-find Patterns More (+ Offset 1) High)
          [match-at Offset Match]))))

(define st.binary-split-parts
  Patterns Bytes Offset Low High Global Acc ->
    (let Start (if (> Offset Low) Offset Low)
         Match (st.binary-find Patterns (st.skip-bytes Bytes (- Start Offset)) Start High)
      (st.binary-split-step Match Patterns Bytes Offset High Global Acc)))

(define st.binary-split-step
  nomatch _ Bytes _ _ _ Acc -> [Bytes | Acc]
  [match-at Position Size] Patterns Bytes Offset High Global Acc ->
    (let PrefixSize (- Position Offset)
         Prefix (st.take-items Bytes PrefixSize)
         Rest (st.skip-bytes Bytes (+ PrefixSize Size))
         Next (+ Position Size)
      (if Global (st.binary-split-parts Patterns Rest Next Next High Global [Prefix | Acc])
        [Rest Prefix | Acc])))

(define st.binary-trim
  [[] | More] trailing -> (st.binary-trim More trailing)
  [[] | More] all -> (st.binary-trim More all)
  [Part | More] all -> [Part | (st.binary-trim More all)]
  Parts _ -> Parts)

(define st.binary-longest
  [] _ _ Best -> Best
  [Pattern | More] Bytes Limit Best ->
    (let Size (length Pattern)
      (st.binary-longest More Bytes Limit
        (if (and (> Size Best) (<= Size Limit) (st.binary-prefix? Pattern Bytes)) Size Best))))

(define st.binary-prefix?
  [] _ -> true
  [Byte | Pattern] [Byte | Bytes] -> (st.binary-prefix? Pattern Bytes)
  _ _ -> false)

(define st.items-list
  [] -> [ev-nil]
  [Item | More] -> [ev-cons Item (st.items-list More)])

(define st.make-tuple
  [ev-int Size] Value _ ->
    (if (or (= (sn.sign Size) "-") (= (sn.mag-compare Size "16777215") gt))
      [error "error" [ev-atom "badarg"]]
      (if (= (sn.mag-compare Size "4096") gt)
        [blocked "tuple construction exceeds the Shen resource budget"]
        [ok [ev-tuple (st.repeat (sn.small-from-mag Size) Value [])]]))
  Size _ Context ->
    (if (= (sr.integer-status Size Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic tuple arity is undecided"]))

(define st.repeat
  0 _ Items -> Items
  N Value Items -> (st.repeat (- N 1) Value [Value | Items]))

(define st.pairs-list
  [] -> [ev-nil]
  [[K V] | More] -> [ev-cons [ev-tuple [K V]] (st.pairs-list More)])

(define st.nonlist?
  Name Context ->
    (let Refinement (sr.refinement Name Context)
      (or (= Refinement nonlist) (= Refinement integer))))
(define st.symbolic-list-error
  Name Context Reason ->
    (if (st.nonlist? Name Context) [error "error" [ev-atom "badarg"]]
        [blocked Reason]))
(define st.reverse-list
  [ev-nil] Tail _ -> [ok Tail]
  [ev-cons Head Rest] Tail Context -> (st.reverse-list-tail Rest [ev-cons Head Tail] Context)
  [ev-var Name] Tail Context ->
    (st.reverse-symbolic-fact
      (sr.scoped-fact "Erlang.lists" "reverse" [[ev-var Name] Tail] Context) Name Context)
  _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.reverse-symbolic-fact
  [found Value] _ _ -> [ok Value]
  _ Name Context -> (st.symbolic-list-error Name Context "symbolic list reverse is undecided"))

\\ Only a checked, exact recursive call may rewrite the reverse step.
(define st.reverse-list-tail
  List Tail Context ->
    (st.reverse-list-tail-fact (sr.scoped-fact "Erlang.lists" "reverse" [List Tail] Context)
      List Tail Context))
(define st.reverse-list-tail-fact
  [found Value] _ _ _ -> [ok Value]
  _ List Tail Context -> (st.reverse-list List Tail Context))

(define st.list-member
  Item List Context -> (st.list-member-search Item List Context no))

(define st.list-member-search
  _ [ev-nil] _ unknown -> [blocked "symbolic membership equality is undecided"]
  _ [ev-nil] _ Result -> (sr.truth-result Result)
  Item [ev-cons Head Tail] Context Result ->
    (st.list-member-head (sr.equal Item Head Context true) Item Tail Context Result)
  _ _ _ unknown -> [blocked "symbolic membership equality is undecided"]
  _ [ev-var Name] Context _ ->
    (st.symbolic-list-error Name Context "symbolic list membership is undecided")
  _ _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.list-member-head
  yes _ _ _ _ -> [ok [ev-atom "true"]]
  no Item Tail Context Result -> (st.list-member-search Item Tail Context Result)
  _ Item Tail Context _ -> (st.list-member-search Item Tail Context unknown))

(define st.list-key-search
  Key [ev-int Position] List Context Mode ->
    (if (and (not (= (sn.compare-int Position "1") lt))
             (= (sn.compare-int Position "576460752303423488") lt))
      (st.list-find-key Key Position List Context Mode no)
      [error "error" [ev-atom "badarg"]])
  _ Position _ Context _ ->
    (if (= (sr.integer-status Position Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic tuple position is undecided"]))

(define st.list-find-key
  _ _ [ev-nil] _ _ Result -> (sr.truth-result Result)
  Key Position [ev-cons [ev-tuple Items] Tail] Context Mode Result ->
    (if (= (sn.compare-int Position (sn.small-decimal (length Items))) gt)
      (st.list-find-key Key Position Tail Context Mode Result)
      (let Index (- (sn.small-from-mag Position) 1)
           Item (hd (st.drop-count Index Items))
        (st.list-found-key (st.list-key-equal Key Item Context) Items Key Position Tail Context Mode Result)))
  Key Position [ev-cons Head Tail] Context Mode Result ->
    (let Comparison (if (st.undecided-shape? Head Context) unknown no)
      (st.list-found-key Comparison [] Key Position Tail Context Mode Result))
  _ _ _ _ _ unknown -> [blocked "symbolic tuple key search is undecided"]
  _ _ [ev-var Name] Context _ _ ->
    (st.symbolic-list-error Name Context "symbolic key search list is undecided")
  _ _ _ _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.list-key-equal
  [ev-int Key] [ev-float Sign Exponent Fraction] _ ->
    (let Integer (if (and (= (sn.mag-compare (sn.mag Key) "9007199254740992") gt)
             (and (not (= (sn.compare-int Key "-576460752303423488") lt))
                  (= (sn.compare-int Key "576460752303423488") lt)))
      (sn.round-small-float-key Key) Key)
      (sn.equal-integer-float Integer Sign Exponent Fraction))
  Key Item Context -> (sr.equal Item Key Context false))

(define st.list-found-key
  yes Items _ _ _ _ find _ -> [ok [ev-tuple Items]]
  yes _ _ _ _ _ member _ -> [ok [ev-atom "true"]]
  no _ Key Position Tail Context Mode Result -> (st.list-find-key Key Position Tail Context Mode Result)
  unknown _ Key Position Tail Context member _ -> (st.list-find-key Key Position Tail Context member unknown)
  _ _ _ _ _ _ _ _ -> [blocked "symbolic tuple key equality is undecided"])

(define st.list-length
  [ev-nil] _ -> [ok [ev-int "0"]]
  [ev-cons _ Tail] Context -> (st.list-length-step (st.list-length Tail Context))
  [ev-var Name] Context ->
    (let Known (st.list-length-witness Name Context)
      (if (= Known missing)
        (st.symbolic-list-error Name Context "symbolic list length is undecided")
        [ok Known]))
  _ _ -> [error "error" [ev-atom "badarg"]])
(define st.list-length-witness
  Name [[list-length Name Size] | _] -> Size
  Name [_ | More] -> (st.list-length-witness Name More)
  _ [] -> missing)
(define st.list-length-step
  [ok [ev-int N]] -> [ok [ev-int (st.decimal-increment N)]]
  [ok Size] -> [ok (sn.add-normal Size [ev-int "1"])]
  Other -> Other)
(define st.decimal-increment
  Text -> (st.codes-string (reverse (st.increment-digits (reverse (st.string-codes Text))))))
(define st.string-codes
  "" -> []
  Text -> [(string->n (pos Text 0)) | (st.string-codes (tlstr Text))])
(define st.codes-string
  [] -> ""
  [Code | More] -> (cn (n->string Code) (st.codes-string More)))
(define st.increment-digits
  [] -> [49]
  [Code | More] ->
    (if (< Code 57) [(+ Code 1) | More]
        [48 | (st.increment-digits More)]))
(define st.count-decimal
  0 Text -> Text
  N Text -> (st.count-decimal (- N 1) (st.decimal-increment Text)))
(define st.list-append
  [ev-nil] Right _ -> [ok Right]
  [ev-cons H T] Right Context -> (st.list-append-step (st.list-append-tail T Right Context) H)
  [ev-var Name] [ev-nil] Context -> [ok [ev-var Name]]
    where (not (= (st.list-length-witness Name Context) missing))
  [ev-var Name] Right Context ->
    (st.append-symbolic-fact
      (sr.scoped-fact "Erlang.erlang" "++" [[ev-var Name] Right] Context) Name Context)
  _ _ _ -> [error "error" [ev-atom "badarg"]])
(define st.append-symbolic-fact
  [found Value] _ _ -> [ok Value]
  _ Name Context -> (st.symbolic-list-error Name Context "symbolic list append is undecided"))
\\ A proven exact return for this recursive tail call is a lexical rewrite.
\\ The initial call still unfolds, even if a fact names that whole call.
(define st.list-append-tail
  Left Right Context ->
    (st.list-append-tail-fact (sr.scoped-fact "Erlang.erlang" "++" [Left Right] Context)
      Left Right Context))
(define st.list-append-tail-fact
  [found Value] _ _ _ -> [ok Value]
  _ Left Right Context -> (st.list-append Left Right Context))
(define st.list-append-step
  [ok Tail] Head -> [ok [ev-cons Head Tail]]
  Other _ -> Other)
(define st.proper-list-status
  [ev-nil] _ -> yes
  [ev-cons _ Tail] Context -> (st.proper-list-status Tail Context)
  [ev-var Name] Context -> (if (st.nonlist? Name Context) no unknown)
  _ _ -> no)
(define st.list-subtract
  Left Right Context ->
    (st.list-subtract-status (st.proper-list-status Left Context)
                             (st.proper-list-status Right Context) Left Right Context))
(define st.list-subtract-status
  yes yes Left Right Context ->
    (st.list-subtract-right Right Left Context)
  no _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  _ no _ _ _ -> [error "error" [ev-atom "badarg"]]
  _ _ _ _ _ -> [blocked "symbolic list subtraction is undecided"])
(define st.list-subtract-right
  [ev-nil] Left _ -> [ok Left]
  [ev-cons Head Tail] Left Context ->
    (st.list-subtract-next (st.list-remove-first Head Left Context) Tail Context)
  _ _ _ -> [blocked "symbolic list subtraction is undecided"])
(define st.list-subtract-next
  [removed Left] Tail Context -> (st.list-subtract-right Tail Left Context)
  unknown _ _ -> [blocked "symbolic list equality is undecided"])
(define st.list-remove-first
  _ [ev-nil] _ -> [removed [ev-nil]]
  Value [ev-cons Head Tail] Context ->
    (st.list-remove-compare (st.equal Value Head Context true) Value Head Tail Context))
(define st.list-remove-compare
  yes _ _ Tail _ -> [removed Tail]
  no Value Head Tail Context ->
    (st.list-remove-after (st.list-remove-first Value Tail Context) Head)
  unknown _ _ _ _ -> unknown)
(define st.list-remove-after
  [removed Tail] Head -> [removed [ev-cons Head Tail]]
  unknown _ -> unknown)
(define st.map-from-keys
  [ev-nil] _ _ Pairs -> [ok [ev-map (reverse Pairs)]]
  [ev-cons Key Tail] Value Context Pairs ->
    (st.map-from-keys Tail Value Context [[Key Value] | Pairs])
  [ev-var Name] _ Context _ ->
    (st.symbolic-list-error Name Context "symbolic map keys list is undecided")
  _ _ _ _ -> [error "error" [ev-atom "badarg"]])

(define st.map-from-list
  [ev-nil] _ -> [ok [ev-map []]]
  [ev-cons [ev-tuple [K V]] Tail] Context ->
    (st.map-from-list-step (st.map-from-list Tail Context) K V)
  [ev-cons [ev-var _] _] _ -> [blocked "symbolic map pair is undecided"]
  [ev-var _] _ -> [blocked "symbolic map list conversion is undecided"]
  _ _ -> [error "error" [ev-atom "badarg"]])
(define st.map-from-list-step
  [ok [ev-map Pairs]] Key Value -> [ok [ev-map (append Pairs [[Key Value]])]]
  Other _ _ -> Other)

(define st.bool
  yes -> [ok [ev-atom "true"]]
  no -> [ok [ev-atom "false"]]
  _ -> [blocked "symbolic predicate is undecided"])

(define st.known-shape-bool
  Value Expected Context -> (let Actual (sr.shape-in-context Value Context)
    (if (= Actual unknown) [blocked "symbolic type predicate is undecided"]
        [ok [ev-atom (if (= Actual Expected) "true" "false")]])))
(define st.symbolic-is-list
  Name Context ->
    (if (not (= (st.list-length-witness Name Context) missing))
      [ok [ev-atom "true"]]
      (if (or (= (sr.refinement Name Context) nonlist)
            (not (= (sr.shape-in-context [ev-var Name] Context) unknown)))
      [ok [ev-atom "false"]]
      [blocked "symbolic list predicate is undecided"])))
(define st.number-shape
  integer -> [ok [ev-atom "true"]]
  float -> [ok [ev-atom "true"]]
  unknown -> [blocked "symbolic number predicate is undecided"]
  _ -> [ok [ev-atom "false"]])
(define st.map-generator
  _ [visible []] _ -> [ok [ev-atom "none"]]
  _ [visible [[Key Value]]] _ -> [ok [ev-tuple [Key Value [ev-atom "none"]]]]
  _ unknown _ -> [blocked "symbolic map key comparison is undecided"]
  Pairs [visible Visible] Context ->
    (let Selection (st.map-order-assignment Pairs Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Pairs Visible]
          [blocked "map generator order or visible keys are undecided"])
        [ok (st.map-generator-chain Selection)])))
(define st.map-generator-chain
  [] -> [ev-atom "none"]
  [[Key Value] | More] -> [ev-tuple [Key Value (st.map-generator-chain More)]])
(define st.map-permutations
  [] -> [[]]
  [Head | More] -> (st.map-permute-insertions (st.map-permutations More) Head))
(define st.map-permute-insertions
  [] _ -> []
  [Permutation | More] Value ->
    (append (st.map-insert-everywhere Value Permutation)
            (st.map-permute-insertions More Value)))
(define st.map-insert-everywhere
  Value [] -> [[Value]]
  Value [Head | More] ->
    [[Value | [Head | More]] | (st.map-insert-after-head Head (st.map-insert-everywhere Value More))])
(define st.map-insert-after-head
  _ [] -> []
  Head [Permutation | More] -> [[Head | Permutation] | (st.map-insert-after-head Head More)])

\\ Outside exhaustive search, return a list only when its projection is
\\ identical for every permutation of the visible bindings.
(define st.map-enumerate
  Kind [ev-map Pairs] Context ->
    (st.map-enumerate-select Kind Pairs (st.visible Pairs) Context)
  pairs [ev-atom "none"] _ -> [blocked "maps:to_list iterator representation is unsupported"]
  pairs [ev-tuple [_ _ _]] _ -> [blocked "maps:to_list iterator representation is unsupported"]
  pairs [ev-cons _ _] _ -> [blocked "maps:to_list iterator representation is unsupported"]
  pairs [ev-var _] _ -> [blocked "symbolic maps:to_list input may be an iterator"]
  _ Input Context -> (st.map-input-error Input Context))
(define st.map-enumerate-select
  _ _ [visible []] _ -> [ok [ev-nil]]
  Kind _ [visible [Only]] _ -> (st.map-enumerate-visible Kind [visible [Only]])
  _ _ unknown _ -> [blocked "symbolic map key comparison is undecided"]
  Kind Pairs [visible Visible] Context ->
    \\ OTP 27 and 29 project keys and values in the same order: both
    \\ traverse flatmap slots or the same HAMT iterator direction. to_list
    \\ uses maps:iterator/1 instead.
    (let Key [map-enumeration-order (if (= Kind pairs) pairs keys-and-values) Pairs]
         Selection (st.map-order-assignment Key Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Key Visible]
          (st.map-enumerate-visible Kind [visible Visible]))
        (st.map-project-selected Kind Selection))))
(define st.map-order-search?
  [[map-order-search] | _] -> true
  [_ | More] -> (st.map-order-search? More)
  [] -> false)
(define st.map-order-assignment
  Pairs [[map-order-assignment Key Permutation] | More] ->
    (if (= Key Pairs) Permutation
      (st.map-order-assignment Pairs More))
  Pairs [_ | More] -> (st.map-order-assignment Pairs More)
  _ [] -> missing)
(define st.ordered-map-callbacks
  _ unknown _ -> [blocked "symbolic map key comparison is undecided"]
  _ [visible []] _ -> [ordered []]
  _ [visible [Pair]] _ -> [ordered [Pair]]
  Key [visible Visible] Context ->
    (let Selection (st.map-order-assignment Key Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Key Visible]
          [blocked "map callback order is unspecified"])
        [ordered Selection])))
(define st.map-combine-plan
  _ unknown _ _ -> unknown
  Operation [visible Visible] Other Context ->
    (st.map-combine-plan-pairs Operation Visible Other Context [] []))
(define st.map-combine-plan-pairs
  _ [] _ _ Calls Extra -> [plan (reverse Calls) (reverse Extra)]
  Operation [[Key Value] | More] Other Context Calls Extra ->
    (st.map-combine-plan-entry Operation (st.map-find Key Other Context)
      [Key Value] More Other Context Calls Extra))
(define st.map-combine-plan-entry
  _ unknown _ _ _ _ _ _ -> unknown
  "intersect_with" absent _ More Other Context Calls Extra ->
    (st.map-combine-plan-pairs "intersect_with" More Other Context Calls Extra)
  "merge_with" absent Pair More Other Context Calls Extra ->
    (st.map-combine-plan-pairs "merge_with" More Other Context Calls [Pair | Extra])
  "intersect_with" [found Right] [Key Left] More Other Context Calls Extra ->
    (st.map-combine-plan-pairs "intersect_with" More Other Context [[Key Left Right] | Calls] Extra)
  "merge_with" [found Left] [Key Right] More Other Context Calls Extra ->
    (st.map-combine-plan-pairs "merge_with" More Other Context [[Key Left Right] | Calls] Extra))
(define st.map-project-selected
  _ [] -> [ok [ev-nil]]
  Kind [[Key Value] | More] ->
    (st.map-enumerate-prepend (st.map-projection Kind Key Value)
      (st.map-project-selected Kind More)))
(define st.map-enumerate-visible
  _ [visible []] -> [ok [ev-nil]]
  Kind [visible [[Key Value]]] ->
    [ok [ev-cons (st.map-projection Kind Key Value) [ev-nil]]]
  values [visible [[_ Value] | More]] ->
    (st.map-enumerate-prepend Value (st.map-enumerate-repeated Value More))
  _ _ -> [blocked "map enumeration order or visible keys are undecided"])
(define st.map-projection
  keys Key _ -> Key
  values _ Value -> Value
  pairs Key Value -> [ev-tuple [Key Value]])
(define st.map-enumerate-repeated
  _ [] -> [ok [ev-nil]]
  Value [[_ Value] | More] ->
    (st.map-enumerate-prepend Value (st.map-enumerate-repeated Value More))
  _ _ -> [blocked "map value enumeration order is undecided"])
(define st.map-enumerate-prepend
  Value [ok Tail] -> [ok [ev-cons Value Tail]]
  _ Blocked -> Blocked)

\\ OTP 27 uses the first version property. It stops even on a bare
\\ atom or a tuple of the wrong arity whose first field is the key.
\\ Require an explicit version to keep the result independent of OTP's default.
(define st.explicit-version-two-set?
  [ev-cons [ev-tuple [Key | Fields]] Tail] Context ->
    (st.set-version-option (sr.equal Key [ev-atom "version"] Context true) Fields Tail Context)
  [ev-cons Option Tail] Context ->
    (if (and (not (st.undecided-shape? Option Context))
             (not (= Option [ev-atom "version"])))
      (st.explicit-version-two-set? Tail Context)
      false)
  _ _ -> false)

(define st.set-version-option
  yes [[ev-int "2"]] _ _ -> true
  no _ Tail Context -> (st.explicit-version-two-set? Tail Context)
  _ _ _ _ -> false)

(define st.set-subset
  [] _ _ -> (st.bool yes)
  [[Key _] | More] Right Context ->
    (st.set-subset-found (st.map-find Key Right Context) More Right Context))
(define st.set-subset-found
  [found _] More Right Context -> (st.set-subset More Right Context)
  absent _ _ _ -> (st.bool no)
  unknown _ _ _ -> [blocked "symbolic set membership is undecided"])

(define st.set-nil-values?
  [] -> true
  [[_ [ev-nil]] | More] -> (st.set-nil-values? More)
  _ -> false)
(define st.set-operation
  Mode [visible Left] [visible Right] Context ->
    (if (and (st.set-nil-values? Left) (st.set-nil-values? Right))
      (if (= Mode union) [ok [ev-map (append Right Left)]]
        (st.set-filter Left Right Mode Context []))
      [blocked "set map must hold nil values"])
  _ _ _ _ -> [blocked "symbolic set membership is undecided"])
(define st.set-filter
  [] _ _ _ Acc -> [ok [ev-map (reverse Acc)]]
  [[Key Value] | More] Right Mode Context Acc ->
    (let Hit (st.map-find Key Right Context)
      (if (= Hit unknown) [blocked "symbolic set membership is undecided"]
        (st.set-filter More Right Mode Context
          (if (= (= Hit absent) (= Mode subtract)) [[Key Value] | Acc] Acc)))))

(define st.map-size
  Pairs -> (st.map-size-visible (st.visible Pairs)))
(define st.map-size-result
  Pairs -> (st.map-size-status (st.visible Pairs)))
(define st.map-size-status
  [visible Pairs] -> [ok [ev-int (st.count-decimal (length Pairs) "0")]]
  _ -> [blocked "symbolic map key comparison is undecided"])
(define st.map-size-visible
  [visible Pairs] -> [ok [ev-int (st.count-decimal (length Pairs) "0")]]
  _ -> [blocked "symbolic map key comparison is undecided"])

(define st.map-get
  Key Pairs Context -> (st.map-get-found (st.map-find Key Pairs Context) Key))
(define st.map-get-found
  [found V] _ -> [ok V]
  absent Key -> [error "error" [ev-tuple [[ev-atom "badkey"] Key]]]
  unknown _ -> [blocked "symbolic map key comparison is undecided"])
(define st.map-input-error
  Input Context ->
    (if (st.undecided-shape? Input Context)
      [blocked "symbolic map input is undecided"]
      [error "error" [ev-tuple [[ev-atom "badmap"] Input]]]))

(define st.map-update
  [found _] Key Value Pairs -> [ok [ev-map [[Key Value] | Pairs]]]
  absent Key _ _ -> [error "error" [ev-tuple [[ev-atom "badkey"] Key]]]
  _ _ _ _ -> [blocked "symbolic map key comparison is undecided"])

(define st.map-take
  [found Value] Key Pairs Context ->
    (st.map-take-result Value (st.map-remove-result Key Pairs Context))
  absent _ _ _ -> [ok [ev-atom "error"]]
  _ _ _ _ -> [blocked "symbolic map key comparison is undecided"])

(define st.map-take-result
  Value [ok Map] -> [ok [ev-tuple [Value Map]]]
  _ Result -> Result)

(define st.map-find-result
  Key Pairs Context -> (st.map-find-result-status (st.map-find Key Pairs Context)))
(define st.map-find-result-status
  [found V] -> [ok [ev-tuple [[ev-atom "ok"] V]]]
  absent -> [ok [ev-atom "error"]]
  unknown -> [blocked "symbolic map key comparison is undecided"])
(define st.map-key-result
  Key Pairs Context -> (st.bool (st.map-key-status (st.map-find Key Pairs Context))))
(define st.map-key-status
  [found _] -> yes
  absent -> no
  unknown -> unknown)
(define st.map-remove
  _ [] _ -> []
  Key [[K V] | More] Context ->
    (let E (st.equal Key K Context true)
      (if (= E yes) (st.map-remove Key More Context)
          (if (= E unknown) (sr.fail "undecidable map removal key comparison")
              [[K V] | (st.map-remove Key More Context)]))))
(define st.map-remove-result
  Key Pairs Context -> (st.map-remove-result-check (st.map-has-unknown? Key Pairs Context)
                                                   Key Pairs Context))
(define st.map-remove-result-check
  true _ _ _ -> [blocked "symbolic map key comparison is undecided"]
  false Key Pairs Context -> [ok [ev-map (st.map-remove Key Pairs Context)]])
(define st.map-has-unknown?
  _ [] _ -> false
  Key [[K _] | More] Context ->
    (let Equal (st.equal Key K Context true)
      (if (= Equal unknown) true
          (if (= Equal yes) (st.map-has-unknown? Key More Context)
              (st.map-has-unknown? Key More Context)))))
(define st.visible
  [] -> [visible []]
  [[K V] | More] -> (st.visible-head K V (st.remove-key K More [])))
(define st.visible-head
  K V [visible More] -> (st.visible-prepend K V (st.visible More))
  _ _ unknown -> unknown)
(define st.visible-prepend
  K V [visible More] -> [visible [[K V] | More]]
  _ _ unknown -> unknown)
(define st.remove-key
  _ [] _ -> [visible []]
  K [[Other V] | More] Context ->
    (let E (st.equal K Other Context true)
      (if (= E yes) (st.remove-key K More Context)
          (if (= E unknown) unknown
              (st.remove-key-keep K Other V More Context)))))
(define st.remove-key-keep
  K Other V More Context -> (st.remove-key-prepend Other V (st.remove-key K More Context)))
(define st.remove-key-prepend
  K V [visible More] -> [visible [[K V] | More]]
  _ _ unknown -> unknown)
(define st.tuple-at
  Index Items ->
    (if (not (sr.decimal? Index)) [error "error" [ev-atom "badarg"]]
      (if (= (sr.canonical-int Index) "0") [error "error" [ev-atom "badarg"]]
        (st.tuple-walk Index Items "1"))))
(define st.tuple-walk
  _ [] _ -> [error "error" [ev-atom "badarg"]]
  Index [Value | More] At ->
    (if (= Index At) [ok Value]
        (st.tuple-walk Index More (st.decimal-increment At))))
(define st.tuple-set
  Index Value Items ->
    (if (not (sr.decimal? Index)) [error "error" [ev-atom "badarg"]]
      (if (= (sr.canonical-int Index) "0") [error "error" [ev-atom "badarg"]]
        (st.tuple-set-result (st.tuple-set-walk (sr.canonical-int Index) Value Items "1")))))
(define st.tuple-set-result
  no -> [error "error" [ev-atom "badarg"]]
  Items -> [ok [ev-tuple Items]])
(define st.tuple-set-walk
  _ _ [] _ -> no
  Index Value [Head | More] At ->
    (if (= Index At) [Value | More]
        (st.tuple-set-cons Head (st.tuple-set-walk Index Value More (st.decimal-increment At)))))
(define st.tuple-set-cons
  _ no -> no
  Head More -> [Head | More])

\\ Portable make_hash2 for concrete terms. Normalize each intermediate to an
\\ unsigned word before shifting, as in the OTP implementation.
(define sh.word
  Value -> (shen-jit.bit-and Value 4294967295))
(define sh.const
  N -> (sh.word (* 2654435769 N)))
(define sh.right-mix
  A B C Shift -> (shen-jit.bit-xor (sh.word (- (- A B) C)) (shen-jit.shift-right C Shift)))
(define sh.left-mix
  A B C Shift -> (shen-jit.bit-xor (sh.word (- (- A B) C)) (sh.word (shen-jit.shift-left C Shift))))
(define sh.mix
  A B C ->
    (let A1 (sh.right-mix A B C 13)
         B1 (sh.left-mix B C A1 8)
         C1 (sh.right-mix C A1 B1 13)
         A2 (sh.right-mix A1 B1 C1 12)
         B2 (sh.left-mix B1 C1 A2 16)
         C2 (sh.right-mix C1 A2 B2 5)
         A3 (sh.right-mix A2 B2 C2 3)
         B3 (sh.left-mix B2 C2 A3 10)
         C3 (sh.right-mix C2 A3 B3 15)
      [A3 B3 C3]))
(define sh.hash-words
  A B Kind Hash ->
    (let Constant (sh.const Kind)
      (hd (tl (tl (sh.mix (sh.word (+ Constant A)) (sh.word (+ Constant B)) Hash))))))
(define sh.hash-word
  Word Kind Hash -> (sh.hash-words Word 0 Kind Hash))

(define sh.phash
  Value [ev-int Range] Context ->
    (if (and (not (= (sn.compare-int Range "1") lt))
             (not (= (sn.compare-int Range "4294967296") gt)))
      (sh.hash-result (sh.term Value 0 Context) Range)
      [error "error" [ev-atom "badarg"]])
  _ Range Context ->
    (if (= (sr.integer-status Range Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic hash range is undecided"]))
(define sh.hash-result
  unknown _ -> [blocked "hash depends on a symbolic or opaque term"]
  Hash Range -> [ok [ev-int (sh.word-decimal (shen-jit.remainder Hash (sn.small-from-mag Range)))]])

(define sh.word-decimal
  Word -> (if (< Word 10) (sn.digit-string Word)
    (cn (sh.word-decimal (shen-jit.quotient Word 10))
        (sn.digit-string (shen-jit.remainder Word 10)))))

(define sh.term
  _ unknown _ -> unknown
  [ev-int Integer] Hash _ -> (sh.integer Integer Hash)
  [ev-float Sign Exponent Fraction] Hash _ -> (sh.float Sign Exponent Fraction Hash)
  [ev-atom Name] Hash _ ->
    (let AtomHash (sh.atom-bytes (st.string-codes Name) 0)
      (if (= Hash 0) AtomHash (sh.hash-word AtomHash 3 Hash)))
  [ev-nil] Hash _ -> (if (= Hash 0) 3468870702 (sh.hash-word 2 2 Hash))
  [ev-cons Head Tail] Hash Context -> (sh.list Head Tail Hash 0 0 Context)
  [ev-tuple Items] Hash Context -> (sh.tuple Items (sh.hash-word (length Items) 9 Hash) Context)
  [ev-map Entries] Hash Context -> (sh.map (st.visible Entries) Hash Context)
  [ev-bitstring Bytes LastBits] Hash _ -> (sh.bitstring Bytes LastBits Hash)
  _ _ _ -> unknown)

(define sh.integer
  Integer Hash ->
    (if (and (not (= (sn.compare-int Integer "-134217728") lt))
             (= (sn.compare-int Integer "134217728") lt))
      (let Magnitude (sn.small-from-mag (sn.mag Integer))
        (if (= (sn.sign Integer) "-")
          (sh.hash-word (sh.word (- 0 Magnitude)) 1 (sh.hash-word Magnitude 1 Hash))
          (sh.hash-word Magnitude 1 Hash)))
      (sh.digits (sn.mag Integer) (if (= (sn.sign Integer) "-") 10 11) Hash)))
(define sh.digits
  Magnitude Kind Hash ->
    (let Low (sn.div-mag Magnitude "4294967296")
         High (sn.div-mag (hd Low) "4294967296")
         Next (sh.hash-words (sn.small-from-mag (hd (tl Low))) (sn.small-from-mag (hd (tl High))) Kind Hash)
      (if (= (hd High) "0") Next (sh.digits (hd High) Kind Next))))
(define sh.float
  _ "0" "0" Hash -> (sh.hash-words 0 0 12 Hash)
  Sign Exponent Fraction Hash ->
    (let FractionWords (sn.div-mag Fraction "4294967296")
         High (+ (+ (if (= Sign jtrue) 2147483648 0) (* 1048576 (sn.small-from-mag Exponent)))
                 (sn.small-from-mag (hd FractionWords)))
      (sh.hash-words High (sn.small-from-mag (hd (tl FractionWords))) 12 Hash)))

(define sh.atom-bytes
  [] Hash -> Hash
  [First Second | More] Hash ->
    (if (and (or (= First 194) (= First 195)) (and (>= Second 128) (<= Second 191)))
      (sh.atom-bytes More (sh.atom-byte (+ 128 (* (- First 194) 64) (- Second 128)) Hash))
      (sh.atom-bytes [Second | More] (sh.atom-byte First Hash)))
  [Byte] Hash -> (sh.atom-byte Byte Hash))
(define sh.atom-byte
  Byte Hash ->
    (let Word (sh.word (+ (* Hash 16) Byte))
         Top (shen-jit.bit-and Word 4026531840)
      (shen-jit.bit-xor (shen-jit.bit-xor Word Top) (shen-jit.shift-right Top 24))))

(define sh.list
  [ev-int Byte] Tail Hash Packed Count Context ->
    (let Word (+ (* Packed 256) (sn.small-from-mag Byte))
      (if (= Count 3) (sh.list-next Tail (sh.hash-word Word 4 Hash) 0 0 Context)
        (sh.list-next Tail Hash Word (+ Count 1) Context)))
    where (and (not (= (sn.compare-int Byte "0") lt)) (= (sn.compare-int Byte "256") lt))
  Head Tail Hash Packed Count Context ->
    (sh.term Tail (sh.term Head (sh.flush-list Hash Packed Count) Context) Context))
(define sh.list-next
  [ev-cons Head Tail] Hash Packed Count Context -> (sh.list Head Tail Hash Packed Count Context)
  Tail Hash Packed Count Context -> (sh.term Tail (sh.flush-list Hash Packed Count) Context))
(define sh.flush-list
  Hash _ 0 -> Hash
  Hash Packed _ -> (sh.hash-word Packed 4 Hash))
(define sh.tuple
  [] Hash _ -> Hash
  [Item | More] Hash Context -> (sh.tuple More (sh.term Item Hash Context) Context))
(define sh.map
  [visible []] Hash _ -> (sh.hash-word 0 16 Hash)
  [visible Pairs] Hash Context ->
    (sh.map-result (sh.map-pairs Pairs 0 Context) (sh.hash-word (length Pairs) 16 Hash))
  _ _ _ -> unknown)
(define sh.map-result
  unknown _ -> unknown
  Pairs Hash -> (sh.hash-word Pairs 19 Hash))
(define sh.map-pairs
  _ unknown _ -> unknown
  [] Hash _ -> Hash
  [[Key Value] | More] Hash Context ->
    (let Pair (sh.term Value (sh.term Key 0 Context) Context)
      (if (= Pair unknown) unknown
        (sh.map-pairs More (shen-jit.bit-xor Hash Pair) Context))))

(define sh.bitstring
  [] _ Hash -> (sh.word (+ (sh.const 13) Hash))
  Bytes "0" Hash -> (sh.block-bytes (map (/. Byte (sn.small-from-mag Byte)) Bytes) (length Bytes)
                                 2654435769 2654435769 (sh.word (+ (sh.const 13) Hash)))
  Bytes LastBits Hash ->
    (sh.partial-bitstring (sn.rev Bytes []) (sn.small-from-mag LastBits) Hash))
(define sh.partial-bitstring
  [Last | Reversed] Bits Hash ->
    (let Whole (map (/. Byte (sn.small-from-mag Byte)) (sn.rev Reversed []))
         Blocks (sh.block-bytes Whole (length Whole) 2654435769 2654435769 (sh.word (+ (sh.const 13) Hash)))
      (sh.hash-words Bits (shen-jit.shift-right (sn.small-from-mag Last) (- 8 Bits)) 15 Blocks)))
(define sh.block-bytes
  [B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 | More] Total A B C ->
    (sh.next-block More Total (sh.mix (sh.word (+ A (sh.le-word B0 B1 B2 B3)))
                                    (sh.word (+ B (sh.le-word B4 B5 B6 B7)))
                                    (sh.word (+ C (sh.le-word B8 B9 B10 B11)))))
  Bytes Total A B C -> (sh.block-tail (sn.pad-bits Bytes 11) Total A B C))
(define sh.next-block
  More Total [A B C] -> (sh.block-bytes More Total A B C))
(define sh.block-tail
  [B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10] Total A B C ->
    (hd (tl (tl (sh.mix (sh.word (+ A (sh.le-word B0 B1 B2 B3)))
                       (sh.word (+ B (sh.le-word B4 B5 B6 B7)))
                       (sh.word (+ (+ C Total) (sh.le-word 0 B8 B9 B10))))))))
(define sh.le-word
  A B C D -> (+ (+ A (* B 256)) (+ (* C 65536) (* D 16777216))))
