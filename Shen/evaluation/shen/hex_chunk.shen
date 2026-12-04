\\ Isolated structural comparison of OTP's translated decoder loops.
\\ This does not install a theorem rule or admit a certificate.

(define hc.require
  true -> true
  _ -> (simple-error "hex chunk mismatch"))

(define hc.kind
  Node Kind -> (hc.require (= (sr.get Node "kind") Kind)))

(define hc.var
  Node -> (do (hc.kind Node "var") (sr.get Node "name")))

(define hc.literal
  Node Kind Value ->
    (and (hc.kind Node Kind) (hc.require (= (sr.get Node "value") Value))))

(define hc.segment
  Segment "integer" Width Unit Name ->
    (and (hc.require (= (sr.get Segment "type") "integer"))
      (and (hc.require (= (sr.get Segment "unit") [ji Unit]))
        (and (hc.require (= (sr.get Segment "endian") "big"))
          (and (hc.require (= (sr.get Segment "signed") jfalse))
            (and (hc.literal (sr.get Segment "size") "integer" [ji Width])
                 (hc.require (= (hc.var (sr.get Segment "value")) Name)))))))
  Segment "binary" _ Unit Name ->
    (and (hc.require (= (sr.get Segment "type") "binary"))
      (and (hc.require (= (sr.get Segment "unit") [ji Unit]))
        (and (hc.literal (sr.get Segment "size") "atom" "all")
             (hc.require (= (hc.var (sr.get Segment "value")) Name))))))

(define hc.vars
  [] -> []
  [Node | More] -> [(hc.var Node) | (hc.vars More)])

(define hc.segment-vars
  [] -> []
  [Node | More] -> [(hc.var (sr.get Node "value")) | (hc.segment-vars More)])

\\ Block's tail is unit 1; scalar's is unit 8.
(define hc.pattern-segments
  [] [] _ -> false
  [Tail] [Name] Unit -> (hc.segment Tail "binary" 0 Unit Name)
  [Segment | More] [Name | Names] Unit ->
    (and (hc.segment Segment "integer" "8" "1" Name)
         (hc.pattern-segments More Names Unit))
  _ _ _ -> false)

(define hc.head
  Definition Count Block ->
    (let Params (hc.vars (sr.array (sr.get Definition "params")))
      (do (hc.require (= (length Params) 2))
        (hc.require (sr.unique? Params))
        (let Match (sr.get Definition "body")
          (do (hc.kind Match "match")
            (let Exprs (hc.vars (sr.array (sr.get Match "expressions")))
              (do (hc.require (= Exprs (if Block Params [(hd Params)])))
                (let Case (hd (sr.array (sr.get Match "cases")))
                  (do (sr.fields! Case ["body" "patterns" "span"])
                  (let Patterns (sr.array (sr.get Case "patterns"))
                    (do (hc.require (= (length Patterns) (if Block 2 1)))
                      (let Pat (hd Patterns)
                        (do (hc.kind Pat "bitstring_pattern")
                          (let Segments (sr.array (sr.get Pat "segments"))
                            (let Names (hc.segment-vars Segments)
                              (do (hc.require (= (length Names) (+ Count 1)))
                                (hc.require (sr.unique? (append Names Params)))
                                (hc.require (hc.pattern-segments Segments Names
                                  (if Block "1" "8")))
                                (if Block
                                  (hc.require (not (element? (hc.var (hd (tl Patterns)))
                                    (append Names Params))))
                                  true)
                                [Params Names (sr.get Case "body")]))))))))))))))))

(define hc.table-elements
  [] -> []
  [Node | More] ->
    (let Kind (sr.get Node "kind")
      (do (hc.require (or (= Kind "integer") (= Kind "atom")))
          [[Kind (sr.get Node "value")] | (hc.table-elements More)])))

(define hc.lookups
  [] Body Table Results -> [Table (reverse Results) Body]
  [Name | More] Body Table Results ->
    (do (hc.kind Body "bind")
      (let Vars (hc.vars (sr.array (sr.get Body "vars")))
        (do (hc.require (= (length Vars) 1))
          (let Call (sr.get Body "computation")
            (do (hc.kind Call "remote_call")
              (hc.require (= (sr.get Call "module") "Erlang.erlang"))
              (hc.require (= (sr.get Call "name") "element"))
              (let Args (sr.array (sr.get Call "args"))
                (do (hc.require (= (length Args) 2))
                  (hc.require (= (hc.var (hd Args)) Name))
                  (let Tuple (hd (tl Args))
                    (do (hc.kind Tuple "tuple")
                      (let Current (hc.table-elements (sr.array (sr.get Tuple "elements")))
                        (do (hc.require (or (= Table first) (= Table Current)))
                          (hc.lookups More (sr.get Body "body") Current
                            [(hd Vars) | Results])))))))))))))

(define hc.output-segments
  [] [] -> true
  [Segment | More] [Name | Names] ->
    (and (hc.segment Segment "integer" "4" "1" Name)
         (hc.output-segments More Names))
  _ _ -> false)

(define hc.construct
  Body Acc Results Unit ->
    (do (hc.kind Body "bind")
      (let Vars (hc.vars (sr.array (sr.get Body "vars")))
        (do (hc.require (= (length Vars) 1))
          (let Constructor (sr.get Body "computation")
            (do (hc.kind Constructor "bitstring_constructor")
              (let Segments (sr.array (sr.get Constructor "segments"))
                (do (hc.require (= (length Segments) (+ 1 (length Results))))
                  (hc.segment (hd Segments) "binary" 0 Unit Acc)
                  (hc.require (hc.output-segments (tl Segments) Results))
                  [(hd Vars) (sr.get Body "body")]))))))))

(define hc.call
  Body Name Tail Acc ->
    (do (hc.kind Body "local_call")
      (hc.require (= (sr.get Body "name") Name))
      (hc.require (= (hc.vars (sr.array (sr.get Body "args"))) [Tail Acc]))))

(define hc.take
  0 _ -> []
  N [X | More] -> [X | (hc.take (- N 1) More)])

(define hc.drop
  0 Xs -> Xs
  N [_ | More] -> (hc.drop (- N 1) More))

\\ element/2 uses one-based indices.  The decoder's operands are ASCII byte
\\ values, so index 48 is "0", index 65 is "A", and index 97 is "a".
\\ Check every digit in both alphabets, not just the entries seen in a sample.
(define hc.hex-table?
  Table ->
    (and (= (length Table) 111)
      (and (= (hc.take 10 (hc.drop 47 Table))
        [["integer" [ji "0"]] ["integer" [ji "1"]] ["integer" [ji "2"]]
         ["integer" [ji "3"]] ["integer" [ji "4"]] ["integer" [ji "5"]]
         ["integer" [ji "6"]] ["integer" [ji "7"]] ["integer" [ji "8"]]
         ["integer" [ji "9"]]])
        (let Letters [["integer" [ji "10"]] ["integer" [ji "11"]]
                      ["integer" [ji "12"]] ["integer" [ji "13"]]
                      ["integer" [ji "14"]] ["integer" [ji "15"]]]
          (and (= (hc.take 6 (hc.drop 64 Table)) Letters)
               (= (hc.take 6 (hc.drop 96 Table)) Letters))))))

(define hc.last
  [X] -> X
  [_ | More] -> (hc.last More))

\\ Exhaust just one pair of nibbles, using the actual runtime's integer
\\ segment encoding.  Four independent pairs then need this one 16*16 check,
\\ not a 256^4 enumeration.
(define hc.pair-low
  _ 16 -> true
  High Low ->
    (and (= (append (st.integer-segment-bits (sn.small-decimal High) 4 false)
                    (st.integer-segment-bits (sn.small-decimal Low) 4 false))
            (st.integer-segment-bits (sn.small-decimal (+ (* 16 High) Low)) 8 false))
         (hc.pair-low High (+ Low 1))))

(define hc.pair-laws
  16 -> true
  High -> (and (hc.pair-low High 0) (hc.pair-laws (+ High 1))))

(define hc.four-pairs
  [A B C D E F G H] -> [[A B] [C D] [E F] [G H]]
  _ -> (simple-error "expected four nibble pairs"))

(define hc.flatten-pairs
  [] -> []
  [[A B] | More] -> [A B | (hc.flatten-pairs More)])

(define hc.one-loop
  Definition Count Block Loop ->
    (let Head (hc.head Definition Count Block)
      (let Params (hd Head)
        (let Names (hd (tl Head))
          (let Lookups (hc.lookups (hc.take Count Names) (hd (tl (tl Head))) first [])
            (let Table (hd Lookups)
              (let Results (hd (tl Lookups))
                (let Body (hd (tl (tl Lookups)))
                  (do (hc.require (sr.unique? (append Results (append Params Names))))
                    (let Construct (hc.construct Body (hd (tl Params)) Results
                                      (if Block "1" "4"))
                      (do (hc.require (not (element? (hd Construct)
                            (append Results (append Params Names)))))
                        (hc.call (hd (tl Construct)) Loop (hc.last Names) (hd Construct))
                        [Table Results])))))))))))

(define hc.check!
  Files ->
    (let BlockName "-decode_hex1/1-lbc$^0/2-"
      (let Block (sr.lookup-def Files "Erlang.binary" BlockName 2)
        (let Scalar (sr.lookup-def Files "Erlang.binary" "decode_hex2" 2)
          (let BlockFact (hc.one-loop Block 8 true BlockName)
            (let ScalarFact (hc.one-loop Scalar 1 false "decode_hex2")
              (let Table (hd BlockFact)
                (let Results (hd (tl BlockFact))
                  (and (= Table (hd ScalarFact))
                    (and (hc.hex-table? Table)
                      (and (= Results (hc.flatten-pairs (hc.four-pairs Results)))
                           (hc.pair-laws 0))))))))))))

(define hc.check
  Files -> (trap-error (hc.check! Files) (/. Error false)))
