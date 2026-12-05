\\ Control-flow extension for the leanJ pure evaluator. Load after runtime.shen.
\\ The public entry points deliberately keep the existing evaluator's value
\\ and environment representation.

(define sc.comp-kind!
  "bitstring_constructor" Node Env _ _ ->
    (let Fields (sr.fields! Node ["kind" "segments" "span"])
         Segments (sr.array (sr.get Node "segments"))
         Width (sc.integer-segments! Segments Env)
         WidthOK (sr.require (<= Width 4096) "bitstring constructor exceeds the supported width")
      true)
  "try" Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "vars" "computation" "body" "handler" "exception_vars" "span"])
         Variables (sr.array (sr.get Node "vars"))
         Vars (sc.result-binders Variables)
         EV (sr.array (sr.get Node "exception_vars"))
         Arity (sr.require (or (= (length EV) 2) (= (length EV) 3))
                           "try requires class/reason and optional raw exception")
         EVBinders (sr.binders EV)
         UniqueAll (sr.require (sr.unique? (append Vars EVBinders))
                               "duplicate or overlapping try binders")
      (and (sc.comp! (sr.get Node "computation") (sc.with-width (length Variables) Env) Files Module)
           (sc.comp! (sr.get Node "body") (append Vars Env) Files Module)
           (sc.comp! (sr.get Node "handler") (append (sc.handler-env EV Env) Env) Files Module)))
  "andalso" Node Env Files Module -> (sc.short-valid Node Env Files Module)
  "orelse" Node Env Files Module -> (sc.short-valid Node Env Files Module)
  "label" Node Env Files Module ->
    (let Fields (sr.fields! Node ["kind" "label" "body" "continuation" "span"])
         Name (sc.label-name! Node)
      (and (sc.comp! (sr.get Node "continuation") Env Files Module)
           (sc.comp! (sr.get Node "body") [[sc-label Name (sc.result-width Env)] | Env] Files Module)))
  "jump" Node Env _ _ ->
    (let Fields (sr.fields! Node ["kind" "label" "span"])
      (sr.require (= (sc.label-width (sc.label-name! Node) Env) (sc.result-width Env))
        "jump target is outside its lexical scope or has the wrong result width"))
  "nonzero_width" Node Env Files Module ->
    (let Fields (sr.fields! Node ["kind" "size" "body" "span"])
      (and (sc.value! (sr.get Node "size") Env)
           (sc.comp! (sr.get Node "body") Env Files Module)))
  "in" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "value" "elements" "span"])
      (and (sc.value! (sr.get Node "value") Env)
           (sc.values! (sr.array (sr.get Node "elements")) Env)))
  "raise_dynamic" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "class" "reason" "exception" "span"])
      (and (sc.value! (sr.get Node "class") Env)
        (and (sc.value! (sr.get Node "reason") Env)
             (sc.exception! (sr.get Node "exception") Env))))
  "reraise" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "exception" "reason" "span"])
      (and (sc.exception! (sr.get Node "exception") Env)
           (sc.value! (sr.get Node "reason") Env)))
  "stacktrace" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "exception" "span"])
      (sc.exception! (sr.get Node "exception") Env))
  "return" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "values" "span"])
         Values (sr.array (sr.get Node "values"))
         Width (sr.require (= (length Values) (sc.result-width Env)) "return arity mismatch")
      (sc.values! Values Env))
  "cutoff" Node _ _ _ ->
    (let F (sr.fields! Node ["kind" "span"])
      true)
  "bind" Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "vars" "computation" "body" "span"])
         Variables (sr.array (sr.get Node "vars"))
         B (sc.result-binders Variables)
         Unique (sr.require (sr.unique? B) "duplicate bind variable")
      (and (sc.comp! (sr.get Node "computation") (sc.with-width (length Variables) Env) Files Module)
           (sc.comp! (sr.get Node "body") (append B Env) Files Module)))
  "local_call" Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "name" "args" "span"])
         Args (sr.array (sr.get Node "args"))
      (and (sc.values! Args Env)
           (sr.callee! Files Module (sr.get Node "name") (length Args))))
  "remote_call" Node Env Files _ ->
    (let F (sr.fields! Node ["kind" "module" "name" "args" "purity" "dispatches" "span"])
         Args (sr.array (sr.get Node "args"))
      (and (ss.remote-purity! Node)
        (and (sc.values! Args Env)
          (sr.callee! Files (sr.get Node "module") (sr.get Node "name") (length Args)))))
  "fun_call" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "function" "args" "span"])
         Args (sr.array (sr.get Node "args"))
      (and (sc.value! (sr.get Node "function") Env)
           (sc.values! Args Env)))
  "match" Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "expressions" "cases" "span"])
         E (sr.array (sr.get Node "expressions"))
         Marked (sc.token-positions E Env 0)
         Cases (sr.array (sr.get Node "cases"))
         Nonempty (sr.require (not (= Cases [])) "match requires at least one case")
         TokenPatterns (sc.token-patterns! Cases Marked)
      (and (sc.values-match! E Env)
        (sc.cases! Cases (length E) Env Files Module Marked)))
  "raise" Node Env _ _ ->
    (let F (sr.fields! Node ["kind" "class" "reason" "span"])
      (and (sr.require (element? (sr.get Node "class") ["error" "throw" "exit"]) "unsupported exception class")
           (sc.value! (sr.get Node "reason") Env)))
  Kind _ _ _ _ -> (sr.fail (cn "unsupported leanJ control computation: " Kind)))

(define sc.integer-segments!
  [] _ -> 0
  [Segment | More] Env ->
    (let Type (sr.get Segment "type")
         Width (if (= Type "integer") (sc.integer-segment! Segment Env)
           (if (element? Type ["utf8" "utf16" "utf32"])
             (sc.utf-segment! Segment Env)
             (if (= Type "binary") (sc.binary-segment! Segment Env)
               (if (= Type "float") (sc.float-segment! Segment Env)
                 (sr.fail "unsupported bitstring construction segment type")))))
      (+ Width (sc.integer-segments! More Env)))
  _ _ -> (sr.fail "bitstring segments must be an array"))

(define sc.integer-segment!
  Segment Env ->
    (let Fields (sr.fields! Segment ["endian" "signed" "size" "span" "type" "unit" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "bitstring segment endian must be big or little")
         Signed (sr.require (element? (sr.get Segment "signed") [jtrue jfalse])
                            "bitstring segment signed flag must be boolean")
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "bitstring segment unit must be between 1 and 256")
         Unit (sn.small-from-mag UnitText)
         SizeNode (sr.get Segment "size")
         SizeKind (sr.require (element? (sr.get SizeNode "kind") ["integer" "var"])
                              "bitstring segment width must be an integer or scoped variable")
         SizeFields (if (= (sr.get SizeNode "kind") "var")
                      (sr.fields! SizeNode ["kind" "name" "span"])
                      (sr.fields! SizeNode ["kind" "value" "span"]))
         SizeValue (sc.value! SizeNode Env)
         StaticWidth (if (= (sr.get SizeNode "kind") "integer")
           (let Size (sr.integer (sr.get SizeNode "value"))
                SizeOK (sr.require (not (= (sn.compare-int Size "0") lt))
                                   "bitstring segment size must be nonnegative")
                WidthText (st.segment-width Size Unit)
                WidthOK (sr.require (not (= (sn.compare-int WidthText "4096") gt))
                                    "bitstring segment width exceeds the supported limit")
             (sn.small-from-mag WidthText))
           0)
         Value (sc.value! (sr.get Segment "value") Env)
      StaticWidth))
(define sc.utf-segment!
  Segment Env ->
    (let Fields (sr.fields! Segment ["endian" "span" "type" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "UTF segment endian must be big or little")
         Value (sc.value! (sr.get Segment "value") Env)
      32))

(define sc.float-segment!
  Segment Env ->
    (let Fields (sr.fields! Segment ["endian" "size" "span" "type" "unit" "value"])
         Endian (sr.require (element? (sr.get Segment "endian") ["big" "little"])
                            "float segment endian must be big or little")
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "float segment unit must be between 1 and 256")
         Size (sr.get Segment "size")
         SizeKind (sr.require (element? (sr.get Size "kind") ["integer" "var"])
                              "float segment size must be an integer or scoped variable")
         SizeFields (if (= (sr.get Size "kind") "var")
                      (sr.fields! Size ["kind" "name" "span"])
                      (sr.fields! Size ["kind" "span" "value"]))
         SizeValue (sc.value! Size Env)
         StaticWidth (if (= (sr.get Size "kind") "integer")
           (let SizeText (sr.integer (sr.get Size "value"))
                SizeOK (sr.require (not (= (sn.compare-int SizeText "0") lt))
                                   "float segment size must be nonnegative")
                WidthText (st.segment-width SizeText (sn.small-from-mag UnitText))
             (if (= (sn.compare-int WidthText "4096") gt) 0
               (sn.small-from-mag WidthText)))
           0)
         Value (sc.value! (sr.get Segment "value") Env)
      StaticWidth))

(define sc.binary-segment!
  Segment Env ->
    (let Fields (sr.fields! Segment ["size" "span" "type" "unit" "value"])
         UnitText (sr.integer (sr.get Segment "unit"))
         UnitOK (sr.require (and (not (= (sn.compare-int UnitText "1") lt))
                                 (not (= (sn.compare-int UnitText "256") gt)))
                            "binary segment unit must be between 1 and 256")
         Size (sr.get Segment "size")
         SizeFields (if (= (sr.get Size "kind") "var")
                      (sr.fields! Size ["kind" "name" "span"])
                      (sr.fields! Size ["kind" "span" "value"]))
         SizeOK (if (and (= (sr.get Size "kind") "atom")
                         (= (sr.get Size "value") "all")) true
                    (if (= (sr.get Size "kind") "integer")
                      (and (sr.require (not (= (sn.compare-int (sr.integer (sr.get Size "value")) "0") lt))
                                       "binary segment size must be nonnegative")
                           (sc.binary-static-width! (sr.integer (sr.get Size "value")) UnitText))
                      (sc.value! Size Env)))
         Value (sc.value! (sr.get Segment "value") Env)
      0))

(define sc.binary-static-width!
  Size Unit ->
    (let Width (st.segment-width Size (sn.small-from-mag Unit))
      (sr.require (not (= (sn.compare-int Width "4096") gt))
                  "binary segment width must be at most 4096 bits")))

(define sc.eval-bitstring-constructor
  Segments Env Context ->
    (sc.constructor-utf8-result (sc.symbolic-utf8-constructor Segments Env Context)
      Segments Env Context))
(define sc.constructor-utf8-result
  missing [Segment] Env Context ->
    (sc.constructor-segment-result (sc.symbolic-whole-segment Segment Env Context) [Segment] Env)
   missing Segments Env Context ->
     (sc.constructor-segment-result
       (sc.constructor-prefix-result (sc.symbolic-byte-prefix Segments Env Context) Segments Env Context)
       Segments Env)
  Result _ _ _ -> Result)

(define sc.constructor-prefix-result
  missing Segments Env Context -> (sc.symbolic-byte-suffix Segments Env Context)
  Result _ _ _ -> Result)

\\ Keep unknown bytes symbolic. The prefix identifies the scalar and
\\ aligned tail, while unsupported consumers still see a symbolic value.
(define sc.symbolic-utf8-constructor
  [Prefix] Env Context ->
    (sc.symbolic-utf8-prefix (sc.symbolic-utf8-scalar Prefix Env Context)
      [ok [ev-bitstring [] "0"]])
  [Prefix Tail] Env Context ->
    (let Scalar (sc.symbolic-utf8-scalar Prefix Env Context)
      (if (= Scalar missing) missing
        (sc.symbolic-utf8-prefix Scalar (sc.symbolic-aligned-tail Tail Env Context))))
  _ _ _ -> missing)
(define sc.symbolic-utf8-scalar
  Segment Env Context ->
    (if (= (sr.get Segment "type") "utf8")
      (sc.valid-symbolic-scalar (sr.eval-value (sr.get Segment "value") Env) Context)
      missing))
(define sc.valid-symbolic-scalar
  [ev-int Text] _ ->
    (let Value [ev-int Text]
      (if (= (sc.utf-value Value) invalid) missing [concrete-scalar Value]))
  [ev-var Name] Context ->
    (if (and (= (sr.integer-status [ev-var Name] Context) yes)
             (and (= (sn.integer-cut Name "0" Context) at-least)
                  (and (= (sn.integer-cut Name "1114112" Context) below)
                       (or (= (sn.integer-cut Name "55296" Context) below)
                           (= (sn.integer-cut Name "57344" Context) at-least)))))
      [scalar [ev-var Name]]
      missing)
  _ _ -> missing)
(define sc.symbolic-aligned-tail
  Segment Env Context ->
    (if (= (sr.get Segment "type") "binary")
      (let Size (sr.get Segment "size")
           Unit (sr.integer (sr.get Segment "unit"))
           Value (sr.eval-value (sr.get Segment "value") Env)
        (if (and (and (= (sr.get Size "kind") "atom") (= (sr.get Size "value") "all"))
                 (and (element? Unit ["1" "8"]) (= (sr.bitstring-status Value Context true) yes)))
          [ok Value]
          missing))
      missing))
(define sc.symbolic-utf8-prefix
  [scalar Value] [ok Tail] -> [ok [ev-var [utf8-prefix Value Tail]]]
  [concrete-scalar Value] [ok [ev-var Name]] -> [ok [ev-var [utf8-prefix Value [ev-var Name]]]]
  _ _ -> missing)

(define sc.constructor-segment-result
  missing Segments Env -> (sc.eval-bitstring-segments Segments Env [])
  Result _ _ -> Result)

\\ Evaluate the fixed prefix with the ordinary constructor. An opaque aligned
\\ suffix can then be kept without committing to its length or contents.
(define sc.symbolic-byte-prefix
  Segments Env Context -> (sc.symbolic-byte-prefix-tail (reverse Segments) Env Context))
(define sc.symbolic-byte-prefix-tail
  [Tail | Prefix] Env Context ->
    (sc.join-symbolic-byte-prefix (sc.symbolic-aligned-tail Tail Env Context)
      Prefix Env)
  _ _ _ -> missing)
(define sc.join-symbolic-byte-prefix
  [ok [ev-var Tail]] Prefix Env ->
    (sc.pack-symbolic-byte-prefix (sc.eval-bitstring-segments (reverse Prefix) Env []) Tail)
  _ _ _ -> missing)
(define sc.pack-symbolic-byte-prefix
  [ok [ev-bitstring [] "0"]] Tail -> [ok [ev-var Tail]]
  [ok [ev-bitstring Bytes "0"]] [byte-prefix More Tail] ->
    [ok [ev-var [byte-prefix (append Bytes More) Tail]]]
  [ok [ev-bitstring Bytes "0"]] Tail -> [ok [ev-var [byte-prefix Bytes [ev-var Tail]]]]
  _ _ -> missing)

\\ An aligned accumulator followed by a concrete, aligned block. Keep
\\ the entire opaque prefix, and merge successive concrete suffixes.
(define sc.symbolic-byte-suffix
  [Head | More] Env Context ->
    (sc.join-symbolic-byte-suffix (sc.symbolic-aligned-tail Head Env Context)
      (sc.eval-bitstring-segments More Env []))
  _ _ _ -> missing)
(define sc.join-symbolic-byte-suffix
  [ok [ev-var Name]] [ok [ev-bitstring [] "0"]] -> [ok [ev-var Name]]
  [ok [ev-var [byte-suffix Head Bytes]]] [ok [ev-bitstring More "0"]] ->
    [ok [ev-var [byte-suffix Head (append Bytes More)]]]
  [ok [ev-var Name]] [ok [ev-bitstring Bytes "0"]] ->
    [ok [ev-var [byte-suffix [ev-var Name] Bytes]]]
  _ _ -> missing)

\\ For a whole segment, validated alignment can determine that the
\\ original value is returned without enumerating its bytes.
(define sc.symbolic-whole-segment
  Segment Env Context ->
    (if (= (sr.get Segment "type") "binary")
      (let Size (sr.get Segment "size")
        (if (and (= (sr.get Size "kind") "atom") (= (sr.get Size "value") "all"))
          (sc.symbolic-whole-value (sr.eval-value (sr.get Segment "value") Env)
            (sr.integer (sr.get Segment "unit")) Context)
          missing))
      missing))
(define sc.symbolic-whole-value
  [ev-var Name] "1" Context -> [ok [ev-var Name]]
    where (= (sr.bitstring-status [ev-var Name] Context false) yes)
  [ev-var Name] "8" Context -> [ok [ev-var Name]]
    where (= (sr.bitstring-status [ev-var Name] Context true) yes)
  _ _ _ -> missing)

(define sc.eval-bitstring-segments
  [] _ Bits -> [ok (st.pack-bitstring Bits)]
  [Segment | More] Env Bits ->
    (if (= (sr.get Segment "type") "integer")
      (let SizeNode (sr.get Segment "size")
           SizeValue (sc.integer-value (sr.eval-value SizeNode Env))
           UnitText (sr.integer (sr.get Segment "unit"))
           Unit (sn.small-from-mag UnitText)
           Little (= (sr.get Segment "endian") "little")
           Value (sc.integer-value (sr.eval-value (sr.get Segment "value") Env))
        (sc.add-integer-segment SizeValue Value Unit Little More Env Bits))
      (if (= (sr.get Segment "type") "binary")
        (let UnitText (sr.integer (sr.get Segment "unit"))
             Unit (sn.small-from-mag UnitText)
             SizeNode (sr.get Segment "size")
             Size (if (and (= (sr.get SizeNode "kind") "atom")
                           (= (sr.get SizeNode "value") "all"))
                    all (sc.binary-size-value (sr.eval-value SizeNode Env)))
             Value (sr.eval-value (sr.get Segment "value") Env)
          (sc.add-binary-segment Value Unit Size More Env Bits))
      (if (= (sr.get Segment "type") "float")
        (let SizeValue (sc.integer-value (sr.eval-value (sr.get Segment "size") Env))
             Unit (sn.small-from-mag (sr.integer (sr.get Segment "unit")))
             Little (= (sr.get Segment "endian") "little")
             Value (sc.float-value (sr.eval-value (sr.get Segment "value") Env))
          (sc.add-float-segment SizeValue Value Unit Little More Env Bits))
      (let Type (sr.get Segment "type")
           Little (= (sr.get Segment "endian") "little")
           Value (sc.utf-value (sr.eval-value (sr.get Segment "value") Env))
        (sc.add-utf-segment Value Type Little More Env Bits)))))
  _ _ _ -> [blocked "malformed bitstring segments"])
(define sc.integer-segment-width
  [integer Size] Unit ->
    (if (= (sn.compare-int Size "0") lt) invalid
      (let WidthText (st.segment-width Size Unit)
        (if (= (sn.compare-int WidthText "4096") gt) oversized [width WidthText])))
  unknown _ -> unknown
  not-integer _ -> invalid)
(define sc.add-integer-segment
  SizeStatus ValueStatus Unit Little More Env Bits ->
    (sc.add-integer-segment-status (sc.integer-segment-width SizeStatus Unit)
      ValueStatus Little More Env Bits))
(define sc.add-integer-segment-status
  [width WidthText] [integer Value] Little More Env Bits ->
    (let TotalWidth (sn.add-mag (sn.small-decimal (length Bits)) WidthText)
      (if (= (sn.compare-int TotalWidth "4096") gt)
        [blocked "bitstring construction exceeds the supported width"]
        (sc.append-segment-bits
          (st.integer-segment-bits Value (sn.small-from-mag WidthText) Little) More Env Bits)))
  oversized _ _ _ _ _ -> [blocked "bitstring construction exceeds the supported width"]
  _ unknown _ _ _ _ -> [blocked "bitstring segment value is symbolic"]
  unknown _ _ _ _ _ -> [blocked "bitstring segment size is symbolic"]
  _ not-integer _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  invalid _ _ _ _ _ -> [error "error" [ev-atom "badarg"]])
(define sc.utf-value
  [ev-int Value] ->
    (if (and (not (= (sn.compare-int Value "0") lt))
             (and (not (= (sn.compare-int Value "1114111") gt))
               (or (= (sn.compare-int Value "55296") lt)
                   (= (sn.compare-int Value "57343") gt))))
      [scalar (sn.small-from-mag Value)] invalid)
  [ev-add _ _] -> unknown
  Value -> (if (= (sr.shape Value) unknown) unknown not-integer))
(define sc.add-utf-segment
  [scalar Value] Type Little More Env Bits ->
    (sc.append-segment-bits (st.utf-segment-bits Type Value Little) More Env Bits)
  invalid _ _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  not-integer _ _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  unknown _ _ _ _ _ -> [blocked "UTF segment value is symbolic"])
(define sc.float-value
  [ev-float Sign Exponent Fraction] ->
    (if (and (element? Sign [jtrue jfalse])
      (and (not (= (sn.compare-int Exponent "0") lt))
        (and (= (sn.compare-int Exponent "2047") lt)
          (and (not (= (sn.compare-int Fraction "0") lt))
            (= (sn.compare-int Fraction "4503599627370496") lt)))))
      [float Sign Exponent Fraction] invalid)
  [ev-int Integer] -> [integer Integer]
  [ev-float-neg _] -> unknown
  [ev-add _ _] -> unknown
  Value -> (if (= (sr.shape Value) unknown) unknown not-integer))
(define sc.float-conversion
  [ok [ev-float Sign Exponent Fraction]] -> [float Sign Exponent Fraction]
  [error _ _] -> invalid
  _ -> unknown)
(define sc.add-float-segment
  SizeValue Value Unit Little More Env Bits ->
    (sc.add-float-segment-status (sc.integer-segment-width SizeValue Unit)
      Value Little More Env Bits))
(define sc.add-float-segment-status
  [width "64"] [float Sign Exponent Fraction] Little More Env Bits ->
    (let SignBits (if (= Sign jtrue) "9223372036854775808" "0")
         ExponentBits (sn.multiply-mag Exponent "4503599627370496")
         Encoded (sn.add-mag SignBits (sn.add-mag ExponentBits Fraction))
         NewBits (st.integer-segment-bits Encoded 64 Little)
      (sc.append-segment-bits NewBits More Env Bits))
  [width "64"] [integer Integer] Little More Env Bits ->
    (sc.add-float-segment-status [width "64"] (sc.float-conversion (sn.integer-to-float Integer))
      Little More Env Bits)
  [width _] invalid _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  [width _] not-integer _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  [width _] unknown _ _ _ _ -> [blocked "float segment value is symbolic"]
  [width Width] Value Little More Env Bits ->
    (if (element? Width ["16" "32"])
      (let Size (sn.small-from-mag Width)
           Dyadic (st.narrow-float-value Value Size)
           Encoded (st.narrow-float-encode Dyadic Size)
        (sc.add-narrow-float-status Encoded Width Little More Env Bits))
      [error "error" [ev-atom "badarg"]])
  oversized _ _ _ _ _ -> [blocked "bitstring construction exceeds the supported width"]
  unknown _ _ _ _ _ -> [blocked "float segment size is symbolic"]
  invalid _ _ _ _ _ -> [error "error" [ev-atom "badarg"]])
(define st.narrow-float-value
  [float Sign Exponent Fraction] _ -> (sn.float-dyadic Sign Exponent Fraction)
  [integer Integer] 32 ->
    (if (and (not (= (sn.compare-int Integer "-576460752303423488") lt))
             (= (sn.compare-int Integer "576460752303423488") lt))
      [dyadic (if (= (sn.sign Integer) "-") jtrue jfalse) (sn.mag Integer) 0]
      (sn.float-converted (sn.integer-to-float Integer)))
  [integer Integer] _ -> (sn.float-converted (sn.integer-to-float Integer))
  unknown _ -> unknown
  _ _ -> invalid)
(define st.narrow-float-encode
  [dyadic Sign "0" _] Width -> [encoded (st.narrow-float-sign Sign Width)]
  [dyadic Sign Magnitude Power] Width ->
    (let Params (st.narrow-float-params Width)
         Precision (hd Params)
         Minimum (hd (tl Params))
         Maximum (hd (tl (tl Params)))
         Bias (hd (tl (tl (tl Params))))
         Exponent (+ Power (- (length (sn.bits-mag Magnitude)) 1))
      (if (< Exponent Minimum)
        (let Fraction (sn.round-quotient Magnitude "1" (+ Power (- 0 Minimum) Precision))
          (if (= Fraction (st.pow2-decimal Precision))
            (st.narrow-float-pack Sign 1 "0" Precision Width)
            (st.narrow-float-pack Sign 0 Fraction Precision Width)))
        (if (> Exponent Maximum)
          [encoded (st.narrow-float-infinity Sign Width)]
          (let Significand (sn.round-quotient Magnitude "1" (+ Power (- 0 Exponent) Precision))
               Carry (= Significand (st.pow2-decimal (+ Precision 1)))
               ResultExponent (if Carry (+ Exponent 1) Exponent)
               ResultSignificand (if Carry (st.pow2-decimal Precision) Significand)
            (if (> ResultExponent Maximum)
              [encoded (st.narrow-float-infinity Sign Width)]
              (st.narrow-float-pack Sign (+ ResultExponent Bias)
                (sn.sub-mag ResultSignificand (st.pow2-decimal Precision))
                Precision Width))))))
  invalid _ -> invalid
  unknown _ -> unknown)
(define st.narrow-float-params
  16 -> [10 -14 15 15]
  32 -> [23 -126 127 127])
(define st.narrow-float-sign
  jtrue Width -> (st.pow2-decimal (- Width 1))
  _ _ -> "0")
(define st.narrow-float-infinity
  Sign Width ->
    (let Params (st.narrow-float-params Width)
         ExponentBits (if (= Width 16) 5 8)
      (sn.add-mag (st.narrow-float-sign Sign Width)
        (sn.left-shift-mag (sn.sub-mag (st.pow2-decimal ExponentBits) "1")
                           (hd Params)))))
(define st.narrow-float-pack
  Sign Exponent Fraction Precision Width ->
    (let ExponentValue (sn.small-decimal Exponent)
         ExponentPart (sn.left-shift-mag ExponentValue Precision)
         Magnitude (sn.add-mag ExponentPart Fraction)
      [encoded (sn.add-mag (st.narrow-float-sign Sign Width) Magnitude)]))
(define sc.add-narrow-float-status
  [encoded Encoded] Width Little More Env Bits ->
    (sc.append-segment-bits
      (st.integer-segment-bits Encoded (sn.small-from-mag Width) Little) More Env Bits)
  invalid _ _ _ _ _ -> [error "error" [ev-atom "badarg"]]
  unknown _ _ _ _ _ -> [blocked "float segment value is symbolic"])
(define sc.binary-size-value
  [ev-int Size] -> [sized Size]
  [ev-add _ _] -> unknown
  Value -> (if (= (sr.shape Value) unknown) unknown invalid))
(define sc.add-binary-segment
  [ev-bitstring Bytes LastBits] Unit all More Env Bits ->
    (let WidthText (st.bitstring-size Bytes LastBits)
      (if (= (sn.compare-int WidthText "4096") gt)
        [blocked "bitstring construction exceeds the supported width"]
        (let Width (sn.small-from-mag WidthText)
          (if (= (st.small-rem Width Unit) 0)
            (sc.add-binary-prefix Bytes Width More Env Bits)
            [error "error" [ev-atom "badarg"]]))))
  [ev-bitstring Bytes LastBits] Unit [sized Size] More Env Bits ->
    (if (= (sn.compare-int Size "0") lt) [error "error" [ev-atom "badarg"]]
      (let WidthText (st.segment-width Size Unit)
           Available (st.bitstring-size Bytes LastBits)
        (if (= (sn.compare-int WidthText Available) gt)
          [error "error" [ev-atom "badarg"]]
          (if (= (sn.compare-int WidthText "4096") gt)
            [blocked "bitstring construction exceeds the supported width"]
            (sc.add-binary-prefix Bytes (sn.small-from-mag WidthText) More Env Bits)))))
  [ev-bitstring _ _] _ unknown _ _ _ -> [blocked "binary segment size is symbolic"]
  Value _ _ _ _ _ ->
    (if (= (sr.shape Value) unknown) [blocked "binary segment value is symbolic"]
      [error "error" [ev-atom "badarg"]]))

(define sc.add-binary-prefix
  Bytes Width More Env Bits ->
    (if (> (+ (length Bits) Width) 4096)
      [blocked "bitstring construction exceeds the supported width"]
      (let ByteCount (st.small-div (+ Width 7) 8)
           Prefix (st.take-count ByteCount Bytes)
           NewBits (st.take-count Width (st.bytes-to-bits Prefix))
        (sc.append-segment-bits NewBits More Env Bits))))

(define sc.append-segment-bits
  NewBits More Env Bits ->
    (if (> (+ (length Bits) (length NewBits)) 4096)
      [blocked "bitstring construction exceeds the supported width"]
      (sc.eval-bitstring-segments More Env (append Bits NewBits))))

(define sc.integer-value
  [ev-int Value] -> [integer Value]
  [ev-add _ _] -> unknown
  Value -> (if (= (sr.shape Value) unknown) unknown not-integer))

(define sc.exception!
  Node Env ->
    (let Id (sr.binder Node)
      (sr.require (sc.token-bound? Id Env)
                  "raw exception token is not in scope")))

(define sc.token-bound?
  _ [] -> false
  Id [Id | _] -> false
  Id [[Id [sc-exception-token]] | _] -> true
  Id [_ | More] -> (sc.token-bound? Id More))

(define sc.value!
  Node Env ->
    (sc.value-kind! (sr.get Node "kind") Node Env))

(define sc.value-kind!
  "var" Node Env ->
    (let Id (sr.binder Node)
         Bound (sr.require (sr.term-bound? Id Env) "unbound source variable or raw exception used as a term")
      true)
  "cons" Node Env ->
    (let F (sr.fields! Node ["kind" "head" "tail" "span"])
      (and (sc.value! (sr.get Node "head") Env)
           (sc.value! (sr.get Node "tail") Env)))
  Kind Node Env -> (sr.value-kind! Kind Node Env))

(define sc.values!
  [] _ -> true
  [N | Ns] Env -> (and (sc.value! N Env) (sc.values! Ns Env)))

(define sc.values-match!
  [] _ -> true
  [N | Ns] Env ->
    (if (and (= (sr.get N "kind") "var")
             (sc.token-bound? (sr.binder N) Env))
      (sc.values-match! Ns Env)
      (and (sc.value! N Env) (sc.values-match! Ns Env))))

(define sc.token-positions
  [] _ _ -> []
  [N | More] Env Position ->
    (if (and (= (sr.get N "kind") "var")
             (sc.token-bound? (sr.binder N) Env))
      [Position | (sc.token-positions More Env (+ Position 1))]
      (sc.token-positions More Env (+ Position 1))))

(define sc.case-token-binders
  [] _ _ _ -> []
  [Pattern | More] Marked Position Env ->
    (if (and (element? Position Marked) (= (sr.get Pattern "kind") "var"))
      (append [(sr.binder Pattern)] (sc.case-token-binders More Marked (+ Position 1) Env))
      (sc.case-token-binders More Marked (+ Position 1) Env)))

(define sc.token-patterns!
  [] _ -> true
  [Case | More] Marked ->
    (let Patterns (sr.array (sr.get Case "patterns"))
         Check (sc.token-pattern-list! Patterns Marked 0)
      (sc.token-patterns! More Marked)))

(define sc.token-pattern-list!
  [] _ _ -> true
  [Pattern | More] Marked Position ->
    (if (element? Position Marked)
      (and (sr.require (element? (sr.get Pattern "kind") ["var" "wildcard"])
                       "raw exception tokens support only variable or wildcard match patterns")
           (sc.token-pattern-list! More Marked (+ Position 1)))
      (sc.token-pattern-list! More Marked (+ Position 1))))

(define sc.case-env
  Patterns Marked Env ->
    (let Binders (sr.patterns-binders Patterns Env)
         TokenIds (sc.case-token-binders Patterns Marked 0 Env)
         Ordinary (sc.without-ids Binders TokenIds)
      (append Ordinary (append (sc.token-bindings TokenIds) Env))))

(define sc.without-ids
  [] _ -> []
  [Id | More] Excluded ->
    (if (element? Id Excluded) (sc.without-ids More Excluded)
      [Id | (sc.without-ids More Excluded)]))

(define sc.token-bindings
  [] -> []
  [Id | More] -> [[Id [sc-exception-token]] | (sc.token-bindings More)])

(define sc.cases!
  [] _ _ _ _ _ -> true
  [Case | More] Arity Env Files Module Marked ->
    (let F (sr.fields! Case ["patterns" "body" "guard" "span"])
         Patterns (sr.array (sr.get Case "patterns"))
         Width (sr.require (= (length Patterns) Arity) "case pattern arity mismatch")
         Binders (sr.patterns-binders Patterns Env)
         Unique (sr.require (sr.unique? Binders) "repeated pattern binder is unsupported")
         CaseEnv (sc.case-env Patterns Marked Env)
         Body (sc.comp! (sr.get Case "body") CaseEnv Files Module)
         Guard (if (= (sr.get-or Case "guard" missing) missing) true
                   (sc.comp! (sr.get Case "guard") (sc.with-width 1 CaseEnv) Files Module))
      (and Body (and Guard (sc.cases! More Arity Env Files Module Marked)))))

(define sc.handler-env
  [Class Reason Token] _ ->
    [(sr.binder Class)
     (sr.binder Reason)
     [(sr.binder Token) [sc-exception-token]]]
  [Class Reason] _ -> [(sr.binder Class) (sr.binder Reason)])

(define sc.label-name!
  Node ->
    (let Name (sr.get Node "label")
         Valid (sr.require (sr.names? [Name]) "invalid continuation label")
      Name))

(define sc.label-width
  Name [[sc-label Name Width] | _] -> Width
  Name [_ | More] -> (sc.label-width Name More)
  _ [] -> missing)

(define sc.with-width
  Width Env -> [[sc-result-width Width] | Env])

(define sc.result-width
  [[sc-result-width Width] | _] -> Width
  [_ | More] -> (sc.result-width More)
  [] -> 1)

(define sc.result-binders
  [] -> []
  [Binder | More] -> (append (sr.binding-scope Binder) (sc.result-binders More)))

(define sc.result-width!
  Kind Env ->
    (if (element? Kind ["local_call" "remote_call" "fun_call" "bitstring_constructor"
                        "stacktrace" "in" "andalso" "orelse" "raise_dynamic"])
      (sr.require (= (sc.result-width Env) 1) "single-value computation arity mismatch")
      true))

(define sc.label-environment
  Node Env -> [[sc-label (sr.get Node "label") (sr.get Node "continuation") Env] | Env])

(define sc.lookup-label
  Name [[sc-label Name Continuation SavedEnv] | _] -> [found Continuation SavedEnv]
  Name [_ | More] -> (sc.lookup-label Name More)
  _ [] -> missing)

(define sc.comp!
  Node Env Files Module ->
    (let Kind (sr.get Node "kind") Width (sc.result-width! Kind Env)
      (sc.comp-kind! Kind Node Env Files Module)))

\\ Mutual groups are one declaration unit and every member shares purity.
(define sc.mutual!
  Node Files Module ->
    (let F (sr.fields! Node ["kind" "defs" "purity" "dispatches" "span"])
         Defs (sr.array (sr.get Node "defs"))
         Nonempty (sr.require (not (= Defs [])) "mutual requires at least one definition")
         Purity (sr.get Node "purity")
         Pure (sr.require (= Purity "pure") "only pure mutual groups are supported")
         Dispatch (sr.get-or Node "dispatches" jfalse)
         Boolean (sr.require (element? Dispatch [jtrue jfalse]) "mutual dispatch marker must be boolean")
         Members (sc.mutual-defs! Defs Purity Files Module)
         Agreement (sr.require (= Dispatch (sc.mutual-dispatches Defs))
                               "mutual dispatch marker disagrees with its members")
         Gate (if (= Dispatch jtrue) (sc.mutual-apply! Defs Files Module) true)
      true))

(define sc.mutual-defs!
  [] _ _ _ -> true
  [Def | More] Purity Files Module ->
    (and (sr.require (= (sr.get Def "kind") "def") "mutual members must be definitions")
      (and (sr.require (= (sr.get Def "purity") Purity) "mutual definitions must share purity")
        (and (sr.content! "def" Def Files Module)
             (sc.mutual-defs! More Purity Files Module)))))

(define sc.mutual-dispatches
  [] -> jfalse
  [Def | More] ->
    (if (= (sr.get-or Def "dispatches" jfalse) jtrue) jtrue
      (sc.mutual-dispatches More)))

(define sc.mutual-apply!
  Defs Files Module ->
    (let Source (st.module-file Files Module)
         Program (st.module-file Files "Erlang.program")
         SourceApply (sr.require (= (sr.get-or Source "dispatcher_purity" "pure") "apply")
                                 "dispatching mutual group requires an apply dispatcher")
         ProgramApply (sr.require (= (sr.get-or Program "dispatcher_purity" "pure") "apply")
                                  "dispatching mutual group requires an apply program dispatcher")
         Count (sr.require (= (st.fun-table-count Files) 1) "dispatching mutual group requires one table")
         Table (sc.mutual-table! (sr.array (sr.get Program "contents")) Files)
         Keys (sr.require (not (= (st.fun-keys Files) [])) "dispatching mutual group requires a nonempty table")
      (sc.mutual-closures! Defs Files Module)))

(define sc.mutual-table!
  [] _ -> (sr.fail "dispatching mutual group requires a program table")
  [Node | More] Files ->
    (if (= (sr.get Node "kind") "fun_table") (st.fun-table! Node Files "Erlang.program")
      (sc.mutual-table! More Files)))

(define sc.mutual-closures!
  [] _ _ -> true
  [Def | More] Files Module ->
    (and (if (= (sr.get-or Def "dispatches" jfalse) jtrue)
           (st.pure-closure! Files Module (sr.get Def "name")
             (length (sr.array (sr.get Def "params"))) [] true)
           true)
         (sc.mutual-closures! More Files Module)))

(define sc.short-valid
  Node Env Files Module ->
    (let F (sr.fields! Node ["kind" "left" "right" "badbool" "span"])
         Flag (sr.get-or Node "badbool" jfalse)
         ValidFlag (sr.require (element? Flag [jfalse jtrue]) "badbool must be a JSON boolean")
      (and (sc.comp! (sr.get Node "left") Env Files Module)
           (sc.comp! (sr.get Node "right") Env Files Module))))

(define sc.truth
  [ok [ev-atom "true"]] -> yes
  [ok [ev-atom "false"]] -> no
  [ok [ev-var _]] -> unknown
  [ok [ev-exception _ _]] -> unknown
  [ok _] -> badbool
  _ -> other)

(define sc.eval-kind
  "cutoff" _ _ _ _ _ _ -> [blocked "translation cutoff"]
  "bitstring_constructor" Node Env _ _ Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.eval-bitstring-constructor (sr.array (sr.get Node "segments")) Env Context))
  "return" Node Env _ _ _ _ -> (sc.eval-return (sr.eval-values (sr.array (sr.get Node "values")) Env))
  "label" Node Env Files Module Context Fuel ->
    (sc.eval (sr.get Node "body") (sc.label-environment Node Env) Files Module Context Fuel)
  "jump" Node Env Files Module Context Fuel ->
    (sc.eval-jump (sc.lookup-label (sr.get Node "label") Env) Files Module Context Fuel)
  "nonzero_width" Node Env Files Module Context Fuel ->
    (sc.nonzero-width (sc.zero-width-status Node Env Context) Node Env Files Module Context Fuel)
  "andalso" Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.after-and (sc.eval (sr.get Node "left") Env Files Module Context (- Fuel 1))
                    Node Env Files Module Context (- Fuel 1)))
  "orelse" Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.after-or (sc.eval (sr.get Node "left") Env Files Module Context (- Fuel 1))
                   Node Env Files Module Context (- Fuel 1)))
  "try" Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.after-try (sc.eval (sr.get Node "computation") Env Files Module Context (- Fuel 1))
        Node Env Files Module Context (- Fuel 1)))
  "match" Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.eval-cases (sr.array (sr.get Node "cases"))
        (sr.eval-values (sr.array (sr.get Node "expressions")) Env)
        Env Files Module Context (- Fuel 1)))
  "in" Node Env _ _ Context _ ->
    (sc.member (sr.eval-value (sr.get Node "value") Env)
               (sr.eval-values (sr.array (sr.get Node "elements")) Env) Context)
  "raise_dynamic" Node Env _ _ _ _ ->
    (let Class (sr.eval-value (sr.get Node "class") Env)
         Reason (sr.eval-value (sr.get Node "reason") Env)
         Exception (sr.eval-value (sr.get Node "exception") Env)
      (sc.dynamic-error Class Reason))
  "reraise" Node Env _ _ _ _ ->
    (sc.reraise (sr.eval-value (sr.get Node "exception") Env)
                (sr.eval-value (sr.get Node "reason") Env))
  "stacktrace" Node Env _ _ _ _ ->
    (sc.stacktrace (sr.eval-value (sr.get Node "exception") Env))
  Kind Node Env Files Module Context Fuel ->
    (if (element? Kind ["return" "local_call" "remote_call" "fun_call" "bind" "match" "raise"])
      (sr.eval-kind Kind Node Env Files Module Context Fuel)
      [blocked "unsupported control computation"]))

(define sc.eval-jump
  [found Continuation SavedEnv] Files Module Context Fuel ->
    (sc.eval Continuation SavedEnv Files Module Context Fuel)
  missing _ _ _ _ -> [blocked "jump target is outside its lexical scope"])

(define sc.zero-width-status
  Node Env Context -> (sr.equal (sr.eval-value (sr.get Node "size") Env) [ev-int "0"] Context true))

(define sc.nonzero-width
  \\ A zero-width OTP generator can keep matching the same segment.
  yes _ _ _ _ _ _ -> [blocked "zero-width generator may not terminate"]
  no Node Env Files Module Context Fuel -> (sc.eval (sr.get Node "body") Env Files Module Context Fuel)
  _ _ _ _ _ _ _ -> [blocked "generator width is undecided"])

(define sc.dynamic-error
  [ev-atom "error"] R -> [error "error" R]
  [ev-atom "throw"] R -> [error "throw" R]
  [ev-atom "exit"] R -> [error "exit" R]
  [ev-var _] _ -> [blocked "dynamic exception class is undecided"]
  _ _ -> [ok [ev-atom "badarg"]])

(define sc.eval-return
  [Value] -> (if (sc.has-exception-token? Value) [blocked "raw exception token escaped"] [ok Value])
  Values -> (if (sc.values-have-token? Values) [blocked "raw exception token escaped"] [values Values]))

(define sc.bind-results
  [] [] Env -> Env
  [Binder | Binders] [Value | Values] Env ->
    (sc.bind-results Binders Values (sr.bind-value Binder Value Env))
  _ _ _ -> (sr.fail "binding arity mismatch after validation"))

(define sc.has-exception-token?
  [ev-exception _ _] -> true
  _ -> false)

(define sc.values-have-token?
  [] -> false
  [V | Vs] -> (or (sc.has-exception-token? V) (sc.values-have-token? Vs)))

(define sc.member
  Value Elements Context -> (sc.member-status Value Elements Context no))

(define sc.member-status
  _ [] _ Result -> (sr.truth-result Result)
  Value [Other | More] Context Result ->
    (sc.member-next (sr.equal Value Other Context true) Value More Context Result))

(define sc.member-next
  yes _ _ _ _ -> [ok [ev-atom "true"]]
  no Value More Context Result -> (sc.member-status Value More Context Result)
  _ Value More Context _ -> (sc.member-status Value More Context unknown))

(define sc.stacktrace
  [ev-exception _ _] -> [ok [ev-nil]]
  _ -> [blocked "stacktrace requires a known exception token"])

(define sc.reraise
  [ev-exception Class _] Reason -> [error Class Reason]
  _ _ -> [blocked "reraise requires a known raw exception token"])

(define sc.after-and
  [ok V] Node Env Files Module Context Fuel ->
    (if (= (sc.truth [ok V]) yes)
      (sc.eval (sr.get Node "right") Env Files Module Context Fuel)
      (if (= (sc.truth [ok V]) no) [ok [ev-atom "false"]]
        (if (= (sc.truth [ok V]) badbool) (sc.badbool-error "and" V (sr.get-or Node "badbool" jfalse))
          [blocked "andalso left operand undecided"])))
  R _ _ _ _ _ _ -> R)

(define sc.after-or
  [ok V] Node Env Files Module Context Fuel ->
    (if (= (sc.truth [ok V]) yes) [ok [ev-atom "true"]]
      (if (= (sc.truth [ok V]) no)
        (sc.eval (sr.get Node "right") Env Files Module Context Fuel)
        (if (= (sc.truth [ok V]) badbool) (sc.badbool-error "or" V (sr.get-or Node "badbool" jfalse))
          [blocked "orelse left operand undecided"])))
  R _ _ _ _ _ _ -> R)

(define sc.badbool-error
  _ Value jfalse -> [error "error" [ev-tuple [[ev-atom "badarg"] Value]]]
  Op Value jtrue -> [error "error" [ev-tuple [[ev-atom "badbool"] [ev-atom Op] Value]]]
  _ _ _ -> [blocked "invalid badbool flag"])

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

(define sc.unmatched-value
  [Value] -> Value
  Values -> [ev-tuple Values])

(define sc.unmatched-case
  Values ->
    (if (sc.values-have-token? Values)
      [blocked "raw exception token in unmatched case"]
      [error "error" [ev-tuple [[ev-atom "case_clause"] (sc.unmatched-value Values)]]]))

(define sc.eval-cases
  _ _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  [] Values _ _ _ _ _ -> (sc.unmatched-case Values)
  [Case | More] Values Env Files Module Context Fuel ->
    (sc.after-case (sr.match-patterns (sr.array (sr.get Case "patterns")) Values
                           (sc.pattern-match-context Env Context))
      Case More Values Env Files Module Context (- Fuel 1)))

(define sc.pattern-match-context
  Env Context -> [[[sc-pattern-env] Env] | Context])

(define sc.after-case
  [matched Bindings] Case More Values Env Files Module Context Fuel ->
    (let CaseEnv (append Bindings Env)
         Guard (sr.get-or Case "guard" missing)
      (if (= Guard missing)
        (sc.eval (sr.get Case "body") CaseEnv Files Module Context Fuel)
        (sc.after-guard (sc.eval Guard CaseEnv Files Module Context Fuel)
          Case More Values CaseEnv Env Files Module Context Fuel)))
  no _ More Values Env Files Module Context Fuel ->
    (sc.eval-cases More Values Env Files Module Context Fuel)
  _ _ _ _ _ _ _ _ _ -> [blocked "earlier pattern is undecidable"])

(define sc.after-guard
  [ok [ev-atom "true"]] Case _ _ CaseEnv _ Files Module Context Fuel ->
    (sc.eval (sr.get Case "body") CaseEnv Files Module Context Fuel)
  [ok [ev-var _]] _ _ _ _ _ _ _ _ _ -> [blocked "guard result is undecided"]
  [ok [ev-exception _ _]] _ _ _ _ _ _ _ _ _ -> [blocked "guard result is undecided"]
  [ok _] _ More Values _ OuterEnv Files Module Context Fuel ->
    (sc.eval-cases More Values OuterEnv Files Module Context Fuel)
  [error _ _] _ More Values _ OuterEnv Files Module Context Fuel ->
    (sc.eval-cases More Values OuterEnv Files Module Context Fuel)
  Result _ _ _ _ _ _ _ _ _ -> Result)

(define sc.eval
  Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sc.eval-kind (sr.get Node "kind") Node Env Files Module Context (- Fuel 1))))

\\ Follow only an unguarded branch selected by the executable matcher.
\\ An unknown earlier pattern or a selected guard prevents this projection.
(define sc.andalso-projection
  "andalso" Node Module Env Side ->
    (let Operand (sr.get Node Side)
      (sc.andalso-projection (sr.get Operand "kind") Operand Module Env Side))
  "bind" Node Module Env Side ->
    (let Vars (sr.array (sr.get Node "vars"))
         Computation (sr.get Node "computation")
      (if (and (= (sr.get Computation "kind") "return") (= (length Vars) 1))
        (let Values (sr.array (sr.get Computation "values"))
          (if (= (length Values) 1)
            (let Value (sr.eval-value (hd Values) Env)
                 NewEnv (sr.bind-value (hd Vars) Value Env)
                 Body (sr.get Node "body")
              (sc.andalso-projection (sr.get Body "kind") Body Module NewEnv Side))
            missing))
        missing))
  "match" Node Module Env Side ->
    (sc.project-cases (sr.array (sr.get Node "cases"))
      (sr.eval-values (sr.array (sr.get Node "expressions")) Env) Module Env Side)
  "local_call" Node Module Env _ -> (sr.direct-return-claim "local_call" Node Module Env)
  "remote_call" Node Module Env _ -> (sr.direct-return-claim "remote_call" Node Module Env)
  _ _ _ _ _ -> missing)

\\ Select a leaf through an explicit path of short-circuit conjunctions.
\\ Only direct calls at the end of the path are admitted.
(define sc.andalso-path
  Node Module Env [] ->
    (if (element? (sr.get Node "kind") ["local_call" "remote_call"])
      (sr.direct-return-claim (sr.get Node "kind") Node Module Env)
      missing)
  Node Module Env [Side | More] ->
    (if (and (= (sr.get Node "kind") "andalso")
             (element? Side ["left" "right"]))
      (sc.andalso-path (sr.get Node Side) Module Env More)
      missing)
  _ _ _ _ -> missing)

(define sc.project-cases
  [] _ _ _ _ -> missing
  [Case | More] Values Module Env Side ->
    (sc.project-case (sr.match-patterns (sr.array (sr.get Case "patterns")) Values
                        (sc.pattern-match-context Env []))
      Case More Values Module Env Side))

(define sc.project-case
  [matched Bindings] Case _ _ Module Env Side ->
    (if (= (sr.get-or Case "guard" missing) missing)
      (let Body (sr.get Case "body")
        (sc.andalso-projection (sr.get Body "kind") Body Module (append Bindings Env) Side))
      missing)
  no _ More Values Module Env Side -> (sc.project-cases More Values Module Env Side)
  _ _ _ _ _ _ _ -> missing)
