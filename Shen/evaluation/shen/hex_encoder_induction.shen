\\ Experimental, isolated byte-list induction for the actual OTP scalar
\\ encoder. Not registered as a runtime rule or a certificate constructor.
\\ Assumes byte-aligned input and accumulator and offset 1 or 257.
\\ Checks:
\\   loop(prefix ++ rest, offset, acc) =
\\     loop(rest, offset, loop(prefix, offset, acc)).
\\ "emit" is an opaque, total two-byte result of the attested lookup.

(define he.table?
  [] -> true
  [["integer" [ji N]] | More] ->
    (and (not (= (sn.compare-int N "0") lt))
      (and (= (sn.compare-int N "65536") lt) (he.table? More)))
  _ -> false)

(define he.single-var
  Node -> (let Vars (hc.vars (sr.array (sr.get Node "vars")))
    (do (hc.require (= (length Vars) 1)) (hd Vars))))

(define he.call
  Node Module Name Args ->
    (do (hc.kind Node "remote_call")
      (hc.require (= (sr.get Node "module") Module))
      (hc.require (= (sr.get Node "name") Name))
      (hc.require (= (hc.vars (sr.array (sr.get Node "args"))) Args))))

(define he.scalar!
  Files ->
    (let Def (sr.lookup-def Files "Erlang.binary" "encode_hex2" 3)
      (let Params (hc.vars (sr.array (sr.get Def "params")))
        (do (hc.require (= (length Params) 3))
          (hc.require (sr.unique? Params))
          (let Match (sr.get Def "body")
            (do (hc.kind Match "match")
              (hc.require (= (hc.vars (sr.array (sr.get Match "expressions"))) [(hd Params)]))
              (let Cases (sr.array (sr.get Match "cases"))
                (do (hc.require (>= (length Cases) 2))
                  (let ConsCase (hd Cases)
                    (let NilCase (hd (tl Cases))
                      (do (sr.fields! ConsCase ["body" "patterns" "span"])
                        (sr.fields! NilCase ["body" "patterns" "span"])
                        (let Patterns (sr.array (sr.get ConsCase "patterns"))
                          (do (hc.require (= (length Patterns) 1))
                            (let Pattern (hd Patterns)
                              (do (hc.kind Pattern "bitstring_pattern")
                                (let Segments (sr.array (sr.get Pattern "segments"))
                                  (let Names (hc.segment-vars Segments)
                                    (do (hc.require (= (length Names) 2))
                                      (hc.require (sr.unique? (append Params Names)))
                                      (hc.require (hc.pattern-segments Segments Names "8"))
                                      (let NilPatterns (sr.array (sr.get NilCase "patterns"))
                                        (do (hc.require (= (length NilPatterns) 1))
                                          (hc.kind (hd NilPatterns) "bitstring_pattern")
                                          (hc.require (= (sr.array (sr.get (hd NilPatterns) "segments")) []))
                                          (let NilBody (sr.get NilCase "body")
                                            (do (hc.kind NilBody "return")
                                              (hc.require (= (hc.vars (sr.array (sr.get NilBody "values")))
                                                [(hd (tl (tl Params)))]))
                                              (he.scalar-cons! (sr.get ConsCase "body") Params Names)))))))))))))))))))))))

(define he.scalar-cons!
  Body Params Names ->
    (do (hc.kind Body "bind")
      (let Out (he.single-var Body)
        (let Calc (sr.get Body "computation")
          (do (hc.kind Calc "bind")
            (let Index (he.single-var Calc)
              (do (he.call (sr.get Calc "computation") "Erlang.erlang" "+"
                    [(hd Names) (hd (tl Params))])
                (let Lookup (sr.get Calc "body")
                  (do (hc.kind Lookup "remote_call")
                    (hc.require (= (sr.get Lookup "module") "Erlang.erlang"))
                    (hc.require (= (sr.get Lookup "name") "element"))
                    (let Args (sr.array (sr.get Lookup "args"))
                      (do (hc.require (= (length Args) 2))
                        (hc.require (= (hc.var (hd Args)) Index))
                        (let Tuple (hd (tl Args))
                          (do (hc.kind Tuple "tuple")
                            (let Table (hc.table-elements (sr.array (sr.get Tuple "elements")))
                              (do (hc.require (= (length Table) 512))
                                (hc.require (he.table? Table))
                                (let Construct (sr.get Body "body")
                                  (do (hc.kind Construct "bind")
                                    (let AccOut (he.single-var Construct)
                                      (do (hc.require (sr.unique? (append [Out Index AccOut]
                                            (append Params Names))))
                                        (let Constructor (sr.get Construct "computation")
                                          (do (hc.kind Constructor "bitstring_constructor")
                                            (let Segs (sr.array (sr.get Constructor "segments"))
                                              (do (hc.require (= (length Segs) 2))
                                                (hc.segment (hd Segs) "binary" 0 "8"
                                                  (hd (tl (tl Params))))
                                                (hc.segment (hd (tl Segs)) "integer" "16" "1" Out)
                                                (let Call (sr.get Construct "body")
                                                  (do (hc.kind Call "local_call")
                                                    (hc.require (= (sr.get Call "name") "encode_hex2"))
                                                    (hc.require (= (hc.vars (sr.array (sr.get Call "args")))
                                                      [(hd (tl Names)) (hd (tl Params)) AccOut]))
                                                    true)))))))))))))))))))))))))

\\ Attest the first full 8-byte encoder block against the very same lookup
\\ table as the scalar path. This is only a block-step comparison: the
\\ surrounding split and the block loop's termination are not attested here.
(define he.scalar-table
  Files ->
    (let Def (sr.lookup-def Files "Erlang.binary" "encode_hex2" 3)
      (let Case (hd (sr.array (sr.get (sr.get Def "body") "cases")))
        (let Calc (sr.get (sr.get Case "body") "computation")
          (let Lookup (sr.get Calc "body")
            (let Args (sr.array (sr.get Lookup "args"))
              (hc.table-elements (sr.array (sr.get (hd (tl Args)) "elements")))))))))

(define he.block-lookups
  [] Body _ _ Results Used -> [(reverse Results) Body Used]
  [Name | More] Body Offset Table Results Used ->
    (do (hc.kind Body "bind")
      (let Out (he.single-var Body)
        (let Calc (sr.get Body "computation")
          (do (hc.kind Calc "bind")
            (let Index (he.single-var Calc)
              (do (hc.require (sr.unique? [Out Index | Used]))
                (he.call (sr.get Calc "computation") "Erlang.erlang" "+" [Name Offset])
                (let Lookup (sr.get Calc "body")
                  (do (hc.kind Lookup "remote_call")
                    (hc.require (= (sr.get Lookup "module") "Erlang.erlang"))
                    (hc.require (= (sr.get Lookup "name") "element"))
                    (let Args (sr.array (sr.get Lookup "args"))
                      (do (hc.require (= (length Args) 2))
                        (hc.require (= (hc.var (hd Args)) Index))
                        (let Tuple (hd (tl Args))
                          (do (hc.kind Tuple "tuple")
                            (hc.require (= (hc.table-elements
                              (sr.array (sr.get Tuple "elements"))) Table))
                            (he.block-lookups More (sr.get Body "body") Offset Table
                              [Out | Results] [Out | Used]))))))))))))))

(define he.block-output
  [] [] -> true
  [Segment | More] [Result | Results] ->
    (and (hc.segment Segment "integer" "16" "1" Result)
         (he.block-output More Results))
  _ _ -> false)

(define he.block-step!
  Files ->
    (do (he.scalar! Files)
      (let Table (he.scalar-table Files)
        (let Name "-encode_hex1/2-lbc$^0/2-"
          (let Def (sr.lookup-def Files "Erlang.binary" Name 3)
            (let Params (hc.vars (sr.array (sr.get Def "params")))
              (do (hc.require (= (length Params) 3))
                (hc.require (sr.unique? Params))
                (let Match (sr.get Def "body")
                  (do (hc.kind Match "match")
                    (hc.require (= (hc.vars (sr.array (sr.get Match "expressions")))
                      (hc.take 2 Params)))
                    (let Case (hd (sr.array (sr.get Match "cases")))
                      (do (sr.fields! Case ["body" "patterns" "span"])
                        (let Patterns (sr.array (sr.get Case "patterns"))
                          (do (hc.require (= (length Patterns) 2))
                            (let Pat (hd Patterns)
                              (do (hc.kind Pat "bitstring_pattern")
                                (let Segments (sr.array (sr.get Pat "segments"))
                                  (let Names (hc.segment-vars Segments)
                                    (let Other (hc.var (hd (tl Patterns)))
                                      (do (hc.require (= (length Names) 9))
                                        (hc.require (sr.unique? [Other | (append Params Names)]))
                                        (hc.require (hc.pattern-segments Segments Names "1"))
                                        (let Lookups (he.block-lookups (hc.take 8 Names)
                                            (sr.get Case "body") (hc.last Params) Table []
                                            [Other | (append Params Names)])
                                          (let Results (hd Lookups)
                                            (let Body (hd (tl Lookups))
                                              (do (hc.kind Body "bind")
                                                (let Out (he.single-var Body)
                                                  (do (hc.require (not (element? Out (hc.last Lookups))))
                                                    (let Constructor (sr.get Body "computation")
                                                      (do (hc.kind Constructor "bitstring_constructor")
                                                        (let OutSegs (sr.array (sr.get Constructor "segments"))
                                                          (do (hc.require (= (length OutSegs) 9))
                                                            (hc.segment (hd OutSegs) "binary" 0 "1" (hd (tl Params)))
                                                            (hc.require (he.block-output (tl OutSegs) Results))
                                                            (let Call (sr.get Body "body")
                                                              (do (hc.kind Call "local_call")
                                                                (hc.require (= (sr.get Call "name") Name))
                                                                (hc.require (= (hc.vars (sr.array (sr.get Call "args")))
                                                                  [(hc.last Names) Out (hc.last Params)]))
                                                                true)))))))))))))))))))))))))))))))

(define he.block-step
  Files -> (trap-error (he.block-step! Files) (/. Error false)))

\\ Reify both branches using structural sequence constructors. The only
\\ opaque operation, [emit H Mode], is the total 16-bit lookup checked above.
(define he.norm
  [append A B] -> (he.norm-append (he.norm A) (he.norm B))
  [loop L Mode Acc] -> (he.norm-loop (he.norm L) Mode (he.norm Acc))
  [cons Head Tail] -> [cons Head (he.norm Tail)]
  X -> X)

(define he.norm-append
  nil B -> B
  [cons H T] B -> [cons H (he.norm-append T B)]
  A B -> [append A B])

(define he.norm-loop
  nil _ Acc -> Acc
  [cons H T] Mode Acc -> (he.norm-loop T Mode (he.norm-append Acc [emit H Mode]))
  L Mode Acc -> [loop L Mode Acc])

\\ The induction hypothesis is universally quantified over the accumulator.
\\ This rule matches precisely tail/rest/mode and instantiates only Acc.
(define he.apply-ih
  [loop [append tail rest] mode Acc] -> [loop rest mode [loop tail mode Acc]]
  _ -> no-match)

(define he.branches
  [base normalize] [step normalize induction-hypothesis normalize] ->
    (and (= (he.norm [loop [append nil rest] mode acc])
            (he.norm [loop rest mode [loop nil mode acc]]))
      (= (he.norm (he.apply-ih
             (he.norm [loop [append [cons head tail] rest] mode acc])))
         (he.norm [loop rest mode [loop [cons head tail] mode acc]])))
  _ _ -> false)

(define he.check
  Files
    [scalar-encoder-append "Erlang.binary" "encode_hex2"]
    [byte-induction
      [scope "Erlang.binary" "encode_hex2" [offsets 1 257]
        [bytes prefix] [bytes rest] [bytes acc]]
      Base Step] ->
    \\ The byte-list induction hypothesis supplies an explicit result for the
    \\ arbitrary suffix call.  Check the actual OTP block worker in the same
    \\ certificate, so its ordered lookup/append step feeds that recurrence.
    (trap-error
      (and (he.block-step! Files)
        (and (he.scalar! Files) (he.branches Base Step)))
      (/. Error false))
  _ _ _ -> false)
