\\ Scheduler, split and sort above the merge workers.
\\ A recursive call is accepted only at a strictly smaller measure.
\\ Split and the mergel schedulers also keep every element: a clause that
\\ drops one does not certify sortedness, multiplicity, or idempotence.
\\ Comparisons are decided by checked =< facts, closed under transitivity
\\ and swap. An unknown comparison is rejected, never used as an order.

(define ssort.el
  Binder -> [el Binder])

(define ssort.at
  [] _ -> missing
  [Item | _] 0 -> Item
  [_ | More] N -> (ssort.at More (- N 1)) where (> N 0)
  _ _ -> missing)

(define ssort.view
  missing -> missing
  Node -> (ssort.view-kind (sr.get Node "kind") Node))

(define ssort.view-kind
  "nil" _ -> [nil]
  "var" Node -> [var (sr.binder Node)]
  "alias" Node ->
    [alias (sr.binder (sr.get Node "var")) (ssort.view (sr.get Node "pattern"))]
  "cons" Node ->
    [cons (ssort.view (sr.get Node "head")) (ssort.view (sr.get Node "tail"))]
  _ _ -> [other])

(define ssort.mlen
  missing _ -> 0
  Node Force ->
    (let Kind (sr.get Node "kind")
      (if (= Kind "nil") 0
        (if (= Kind "cons") (+ 1 (ssort.mlen (sr.get Node "tail") false))
          (if (= Kind "alias") (ssort.mlen (sr.get Node "pattern") Force)
            (if Force 1 0))))))

(define ssort.smeas
  Desc Runs Acc ForceRuns ForceAcc ->
    (let RA (ssort.mlen Runs ForceRuns)
         AA (ssort.mlen Acc ForceAcc)
         Flag (if (> AA 0) 2 0)
      (+ (* 4 (+ RA AA)) (+ Flag (if Desc 1 0)))))

(define ssort.drop-int?
  Before After Reason ->
    (if (< After Before) true (ssort.note (cn "measure " Reason))))

(define ssort.drop-meas
  BeforeDesc BeforeRuns BeforeAcc BeforeFR BeforeFA
  AfterDesc AfterRuns AfterAcc AfterFR AfterFA Reason ->
    (ssort.drop-int?
      (ssort.smeas BeforeDesc BeforeRuns BeforeAcc BeforeFR BeforeFA)
      (ssort.smeas AfterDesc AfterRuns AfterAcc AfterFR AfterFA)
      Reason))

(define ssort.shorter?
  Big Small Reason ->
    (ssort.drop-int? (ssort.mlen Big false) (ssort.mlen Small false) Reason))

(define ssort.final
  Node -> (if (= (sr.get Node "kind") "bind") (ssort.final (sr.get Node "body")) Node))

(define ssort.comp1
  Node -> (if (= (sr.get Node "kind") "bind") (sr.get Node "computation") missing))

(define ssort.local?
  missing _ _ -> false
  Node Name Arity ->
    (and (= (sr.get Node "kind") "local_call")
      (and (= (sr.get Node "name") Name)
           (= (length (sr.array (sr.get Node "args"))) Arity))))

(define ssort.remote?
  missing _ _ -> false
  Node Module Name ->
    (and (= (sr.get Node "kind") "remote_call")
      (and (= (sr.get Node "module") Module) (= (sr.get Node "name") Name))))

(define ssort.args
  Node -> (sr.array (sr.get Node "args")))

(define ssort.pats
  Case -> (sr.array (sr.get Case "patterns")))

(define ssort.demand
  true _ -> true
  _ Reason -> (if (= (value *ssort-reason*) "") (ssort.note Reason) false))

(define ssort.fn-cases
  Files Name Arity ->
    (let Def (sr.find-def ["Erlang.lists" Name Arity] (sr.defs Files))
      (if (= Def missing) (ssort.note (cn Name " missing"))
        (let Body (sr.get Def "body")
          (if (= (sr.get Body "kind") "match")
            [ok (sr.array (sr.get Def "params")) (sr.array (sr.get Body "cases"))]
            (ssort.note (cn Name " match")))))))

(define ssort.resolved-guard
  Case -> (ssort.resolve (ssort.guard (sr.get-or Case "guard" missing)) []))

(define ssort.need-el
  Expected A B Facts Reason ->
    (if (= (ssort.dec A B Facts) Expected) true
      (ssort.note (cn "undecided " Reason))))

(define ssort.need-dec
  Expected A B Facts Reason ->
    (ssort.need-el Expected (ssort.el A) (ssort.el B) Facts Reason))

(define ssort.guard-sound?
  none _ _ -> true
  ["==" L R] Facts true ->
    (and (ssort.need-el true L R Facts "eq")
         (ssort.need-el true R L Facts "eq"))
  ["==" _ _] Facts false -> true
  [">=" L R] Facts true -> (ssort.need-el true R L Facts "ge")
  [">=" L R] Facts false -> (ssort.need-el false R L Facts "ge")
  ["<" L R] Facts true -> (ssort.need-el false R L Facts "lt")
  ["<" L R] Facts false -> (ssort.need-el true R L Facts "lt")
  [">" L R] Facts true -> (ssort.need-el false L R Facts "gt")
  [">" L R] Facts false -> (ssort.need-el true L R Facts "gt")
  ["=<" L R] Facts true -> (ssort.need-el true L R Facts "le")
  ["=<" L R] Facts false -> (ssort.need-el false L R Facts "le")
  _ _ _ -> (ssort.note "guard"))

(define ssort.denied-sound?
  _ [] _ -> true
  Kinds [[Kinds Guard] | More] Facts ->
    (and (ssort.guard-sound? Guard Facts false)
         (ssort.denied-sound? Kinds More Facts))
  Kinds [_ | More] Facts -> (ssort.denied-sound? Kinds More Facts))

(define ssort.clause-facts
  Inherited Kinds Pending Guard ->
    (ssort.add-guard Guard (ssort.complements Kinds Pending [] Inherited) true))

(define ssort.one-run
  [cons [alias Binder [cons [var _] [var _]]] [nil]] -> Binder
  _ -> missing)

(define ssort.returns-binder?
  Node Binder ->
    (and (= (sr.get Node "kind") "return")
      (let Values (sr.array (sr.get Node "values"))
        (and (= (length Values) 1) (= (ssort.view (hd Values)) [var Binder])))))

(define ssort.returns-nil?
  Node ->
    (and (= (sr.get Node "kind") "return")
         (= (ssort.view (hd (sr.array (sr.get Node "values")))) [nil])))

(define ssort.var-view?
  [var _] -> true
  _ -> false)

(define ssort.cons-on-acc?
  [cons _ Tail] Tail -> true
  _ _ -> false)

(define ssort.m-nil
  Case ->
    (let Pats (ssort.pats Case)
      (ssort.demand (and (= (ssort.view (ssort.at Pats 0)) [nil])
                      (and (= (ssort.view (ssort.at Pats 1)) [nil])
                           (ssort.returns-nil? (sr.get Case "body"))))
        "mergel nil")))

(define ssort.m-one
  Case ->
    (let Pats (ssort.pats Case)
         Binder (ssort.one-run (ssort.view (ssort.at Pats 0)))
      (ssort.demand (and (not (= Binder missing))
                      (and (= (ssort.view (ssort.at Pats 1)) [nil])
                           (ssort.returns-binder? (sr.get Case "body") Binder)))
        "mergel one")))

(define ssort.m-boundary
  Case ->
    (let Pats (ssort.pats Case)
         Body (ssort.final (sr.get Case "body"))
         Acc (ssort.view (ssort.at Pats 1))
      (if (and (= (ssort.view (ssort.at Pats 0)) [nil])
            (and (ssort.var-view? Acc) (ssort.local? Body "rmergel" 2)))
        (let Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 0)) Acc)
                   (= (ssort.view (ssort.at Args 1)) [nil]))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false true
                             true (ssort.at Args 0) (ssort.at Args 1) true false
                             "mergel boundary")
            (ssort.note "mergel boundary")))
        (ssort.note "mergel boundary"))))

(define ssort.m-skip1
  Case ->
    (let Pats (ssort.pats Case)
         Binder (ssort.skip-nil (ssort.view (ssort.at Pats 0)))
         Body (ssort.final (sr.get Case "body"))
      (if (and (not (= Binder missing)) (ssort.local? Body "mergel" 2))
        (let Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 0)) [var Binder])
                   (= (ssort.view (ssort.at Args 1)) (ssort.view (ssort.at Pats 1))))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel skip")
            (ssort.note "mergel skip")))
        (ssort.note "mergel skip"))))

(define ssort.skip-nil
  [cons [nil] [var Binder]] -> Binder
  _ -> missing)

(define ssort.m-reverse
  Case ->
    (let Pats (ssort.pats Case)
         Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
         Run (ssort.one-run (ssort.view (ssort.at Pats 0)))
         Acc (ssort.view (ssort.at Pats 1))
      (if (and (not (= Run missing))
            (and (ssort.var-view? Acc)
              (and (ssort.remote? Comp "Erlang.lists" "reverse")
                   (ssort.local? Body "rmergel" 2))))
        (let Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 1)) [nil])
                   (ssort.cons-on-acc? (ssort.view (ssort.at Args 0)) Acc))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false true
                             true (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel reverse-one")
            (ssort.note "mergel reverse-one")))
        (ssort.note "mergel reverse-one"))))

(define ssort.skip2-binders
  [cons [alias A [cons [var _] [var _]]] [cons [nil] [var L]]] -> [A L]
  _ -> missing)

(define ssort.m-skip2
  Case ->
    (let Pats (ssort.pats Case)
         Found (ssort.skip2-binders (ssort.view (ssort.at Pats 0)))
         Body (ssort.final (sr.get Case "body"))
      (if (and (not (= Found missing)) (ssort.local? Body "mergel" 2))
        (let A (hd Found)
             L (hd (tl Found))
             Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 0)) [cons [var A] [var L]])
                   (= (ssort.view (ssort.at Args 1)) (ssort.view (ssort.at Pats 1))))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel skip2")
            (ssort.note "mergel skip2")))
        (ssort.note "mergel skip2"))))

(define ssort.skip3-binders
  [cons [alias A [cons [var _] [var _]]]
     [cons [alias B [cons [var _] [var _]]] [cons [nil] [var L]]]] -> [A B L]
  _ -> missing)

(define ssort.m-skip3
  Case ->
    (let Pats (ssort.pats Case)
         Found (ssort.skip3-binders (ssort.view (ssort.at Pats 0)))
         Body (ssort.final (sr.get Case "body"))
      (if (and (not (= Found missing)) (ssort.local? Body "mergel" 2))
        (let A (hd Found)
             B (hd (tl Found))
             L (hd (tl (tl Found)))
             Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 0))
                      [cons [var A] [cons [var B] [var L]]])
                   (= (ssort.view (ssort.at Args 1)) (ssort.view (ssort.at Pats 1))))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel skip3")
            (ssort.note "mergel skip3")))
        (ssort.note "mergel skip3"))))

(define ssort.m-three
  Case ->
    (let Pats (ssort.pats Case)
         Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
      (if (and (ssort.local? Comp "merge3_1" 6) (ssort.local? Body "mergel" 2))
        (let CArgs (ssort.args Comp)
             Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at CArgs 1)) [nil])
                   (ssort.var-view? (ssort.view (ssort.at Args 0))))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel three")
            (ssort.note "mergel three")))
        (ssort.note "mergel three"))))

(define ssort.m-two
  Case ->
    (let Pats (ssort.pats Case)
         Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
      (if (and (ssort.local? Comp "merge2_1" 4) (ssort.local? Body "rmergel" 2))
        (let CArgs (ssort.args Comp)
             Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at CArgs 3)) [nil])
                   (= (ssort.view (ssort.at Args 1)) [nil]))
            (ssort.drop-meas false (ssort.at Pats 0) (ssort.at Pats 1) false false
                             true (ssort.at Args 0) (ssort.at Args 1) false false
                             "mergel two")
            (ssort.note "mergel two")))
        (ssort.note "mergel two"))))

(define ssort.raise-body?
  Case ->
    (ssort.demand (= (sr.get (sr.get Case "body") "kind") "raise") "raise"))

(define ssort.mergel-ok?
  Files ->
    (let Found (ssort.fn-cases Files "mergel" 2)
      (if (= Found false) false
        (let Cases (ssort.at Found 2)
          (if (= (length Cases) 10)
            (and (ssort.m-nil (ssort.at Cases 0))
              (and (ssort.m-one (ssort.at Cases 1))
                (and (ssort.m-boundary (ssort.at Cases 2))
                  (and (ssort.m-skip1 (ssort.at Cases 3))
                    (and (ssort.m-reverse (ssort.at Cases 4))
                      (and (ssort.m-skip2 (ssort.at Cases 5))
                        (and (ssort.m-skip3 (ssort.at Cases 6))
                          (and (ssort.m-three (ssort.at Cases 7))
                            (and (ssort.m-two (ssort.at Cases 8))
                                 (and (ssort.raise-body? (ssort.at Cases 9))
                                      (ssort.elements-walk "sched" (ssort.free-of Files "mergel" 2) Cases)))))))))))
            (ssort.note "mergel count"))))))

(define ssort.r-three
  Case Acc ->
    (let Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
         Pats (ssort.pats Case)
      (if (and (ssort.local? Comp "rmerge3_1" 6) (ssort.local? Body "rmergel" 2))
        (let CArgs (ssort.args Comp)
             Args (ssort.args Body)
          (if (= (ssort.view (ssort.at CArgs 1)) [nil])
            (ssort.drop-meas true (ssort.at Pats 0) Acc false false
                             true (ssort.at Args 0) (ssort.at Args 1) false false
                             "rmergel three")
            (ssort.note "rmergel three")))
        (ssort.note "rmergel three"))))

(define ssort.r-two
  Case Acc ->
    (let Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
         Pats (ssort.pats Case)
      (if (and (ssort.local? Comp "rmerge2_1" 4) (ssort.local? Body "mergel" 2))
        (let CArgs (ssort.args Comp)
             Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at CArgs 3)) [nil])
                   (= (ssort.view (ssort.at Args 1)) [nil]))
            (ssort.drop-meas true (ssort.at Pats 0) Acc false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "rmergel two")
            (ssort.note "rmergel two")))
        (ssort.note "rmergel two"))))

(define ssort.r-one
  Case Acc ->
    (let Raw (sr.get Case "body")
         Comp (ssort.comp1 Raw)
         Body (ssort.final Raw)
         Pats (ssort.pats Case)
         Run (ssort.view (ssort.at Pats 0))
      (if (and (ssort.remote? Comp "Erlang.lists" "reverse")
               (ssort.local? Body "mergel" 2))
        (let Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 1)) [nil])
                   (ssort.cons-on-acc? (ssort.view (ssort.at Args 0)) [var (sr.binder Acc)]))
            (ssort.drop-meas true (ssort.at Pats 0) Acc false true
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "rmergel one")
            (ssort.note "rmergel one")))
        (ssort.note "rmergel one"))))

(define ssort.r-boundary
  Case Acc ->
    (let Body (ssort.final (sr.get Case "body"))
         Pats (ssort.pats Case)
      (if (and (= (ssort.view (ssort.at Pats 0)) [nil]) (ssort.local? Body "mergel" 2))
        (let Args (ssort.args Body)
          (if (and (= (ssort.view (ssort.at Args 0)) [var (sr.binder Acc)])
                   (= (ssort.view (ssort.at Args 1)) [nil]))
            (ssort.drop-meas true (ssort.at Pats 0) Acc false false
                             false (ssort.at Args 0) (ssort.at Args 1) false false
                             "rmergel boundary")
            (ssort.note "rmergel boundary")))
        (ssort.note "rmergel boundary"))))

(define ssort.rmergel-ok?
  Files ->
    (let Found (ssort.fn-cases Files "rmergel" 2)
      (if (= Found false) false
        (let Params (ssort.at Found 1)
             Cases (ssort.at Found 2)
             Acc (ssort.at Params 1)
          (if (= (length Cases) 5)
            (and (ssort.r-three (ssort.at Cases 0) Acc)
              (and (ssort.r-two (ssort.at Cases 1) Acc)
                (and (ssort.r-one (ssort.at Cases 2) Acc)
                  (and (ssort.r-boundary (ssort.at Cases 3) Acc)
                    (and (ssort.raise-body? (ssort.at Cases 4))
                         (ssort.elements-walk "sched" (ssort.free-of Files "rmergel" 2) Cases))))))
            (ssort.note "rmergel count"))))))


(define ssort.piece-sub
  B [] -> [[var B]]
  B [[B Pieces] | _] -> Pieces
  B [_ | More] -> (ssort.piece-sub B More))

(define ssort.bag-has?
  _ [] -> false
  Item [Item | _] -> true
  Item [_ | More] -> (ssort.bag-has? Item More))

(define ssort.pieces-view
  [nil] _ _ -> []
  [var B] Subs _ -> (ssort.piece-sub B Subs)
  [alias B Pat] Subs Out ->
    (if (ssort.bag-has? [var B] Out) [[var B]]
      (ssort.pieces-view Pat Subs Out))
  [cons H T] Subs Out ->
    (let Head (ssort.pieces-view H Subs Out)
         Tail (ssort.pieces-view T Subs Out)
      (if (or (= Head missing) (= Tail missing)) missing (append Head Tail)))
  _ _ _ -> missing)

(define ssort.pieces
  Node Subs Out -> (ssort.pieces-view (ssort.view Node) Subs Out))

(define ssort.pieces-seq
  [] _ _ -> []
  [Node | More] Subs Out ->
    (let Here (ssort.pieces Node Subs Out)
         Rest (ssort.pieces-seq More Subs Out)
      (if (or (= Here missing) (= Rest missing)) missing (append Here Rest))))

(define ssort.bag-remove
  _ [] -> missing
  Item [Item | More] -> More
  Item [Other | More] ->
    (let Rest (ssort.bag-remove Item More)
      (if (= Rest missing) missing [Other | Rest])))

(define ssort.bag-eq?
  [] [] -> true
  [Item | More] Other ->
    (let Rest (ssort.bag-remove Item Other)
      (if (= Rest missing) false (ssort.bag-eq? More Rest)))
  _ _ -> false)

(define ssort.output-pieces
  Node Subs -> (ssort.output-kind (sr.get Node "kind") Node Subs))

(define ssort.output-kind
  "raise" _ _ -> []
  "return" Node Subs ->
    (let Values (sr.array (sr.get Node "values"))
      (if (= (length Values) 1) (ssort.pieces (hd Values) Subs []) missing))
  "local_call" Node Subs -> (ssort.pieces-seq (ssort.args Node) Subs [])
  "remote_call" Node Subs ->
    (if (and (ssort.remote? Node "Erlang.lists" "reverse")
             (= (length (ssort.args Node)) 2))
      (ssort.pieces-seq (ssort.args Node) Subs [])
      missing)
  "bind" Node Subs ->
    (let Vars (sr.array (sr.get Node "vars"))
         Got (ssort.output-pieces (sr.get Node "computation") Subs)
      (if (or (= Got missing) (not (= (length Vars) 1))) missing
        (if (= (sr.get (hd Vars) "kind") "var")
          (ssort.output-pieces (sr.get Node "body")
            [[(sr.binder (hd Vars)) Got] | Subs])
          missing)))
  _ _ _ -> missing)

(define ssort.param-covered?
  Param [] -> false
  Param [Expr | More] ->
    (if (and (= (sr.get Expr "kind") "var")
             (= (sr.binder Expr) (sr.binder Param)))
      true (ssort.param-covered? Param More)))

(define ssort.free-params
  [] _ -> []
  [Param | More] Exprs ->
    (let Rest (ssort.free-params More Exprs)
      (if (ssort.param-covered? Param Exprs) Rest [Param | Rest])))

(define ssort.free-of
  Files Name Arity ->
    (let Def (sr.lookup-def Files "Erlang.lists" Name Arity)
         Body (sr.get Def "body")
      (if (= (sr.get Body "kind") "match")
        (ssort.free-params (sr.array (sr.get Def "params"))
                           (sr.array (sr.get Body "expressions")))
        [])))

(define ssort.elements-held?
  _ _ Node -> true where (= (sr.get Node "kind") "raise")
  Pats Extra Node ->
    (let Out (ssort.output-pieces Node [])
         In (ssort.pieces-seq (append Pats Extra) [] Out)
      (if (or (= Out missing) (= In missing)) (ssort.note "split drops")
        (ssort.demand (ssort.bag-eq? In Out) "split drops"))))

(define ssort.elements-walk
  Tag Extra [Case | More] ->
    (and (ssort.elements-held? (ssort.pats Case) Extra (sr.get Case "body"))
         (ssort.elements-walk Tag Extra More))
  _ _ [] -> true)

(define ssort.sched-ok?
  Files -> (and (ssort.mergel-ok? Files) (ssort.rmergel-ok? Files)))

(define ssort.split-target?
  Name -> (element? Name ["split_1" "split_1_1" "split_2" "split_2_1"]))

(define ssort.split-step?
  Name Pats Node ->
    (if (= (sr.get Node "kind") "raise") true
      (if (= (sr.get Node "kind") "local_call")
        (let Callee (sr.get Node "name")
             Args (ssort.args Node)
             ListPat (ssort.at Pats 2)
          (if (ssort.split-target? Callee)
            (ssort.shorter? ListPat (ssort.at Args 2) Name)
            (if (element? Callee ["mergel" "rmergel"])
              (ssort.demand (= (ssort.view ListPat) [nil]) "split base")
              (ssort.note "split call"))))
        (ssort.note "split body"))))

(define ssort.split-walk
  Name Free [Case | More] Pending ->
    (let Pats (ssort.pats Case)
         Kinds (ssort.kinds Pats)
         Guard (ssort.resolved-guard Case)
         Facts (ssort.clause-facts [] Kinds Pending Guard)
         Raw (sr.get Case "body")
         Body (ssort.final Raw)
      (and (ssort.guard-sound? Guard Facts true)
        (and (ssort.denied-sound? Kinds Pending Facts)
          (and (ssort.split-step? Name Pats Body)
            (and (ssort.elements-held? Pats Free Raw)
                 (ssort.split-walk Name Free More [[Kinds Guard] | Pending]))))))
  _ _ [] _ -> true)

(define ssort.split-one?
  Files Name Count ->
    (let Arity (if (element? Name ["split_1" "split_2"]) 5 6)
         Found (ssort.fn-cases Files Name Arity)
      (if (= Found false) false
        (let Cases (ssort.at Found 2)
             Free (ssort.free-of Files Name Arity)
          (if (= (length Cases) Count) (ssort.split-walk Name Free Cases [])
            (ssort.note (cn Name " count")))))))

(define ssort.split-ok?
  Files ->
    (and (ssort.split-one? Files "split_1" 6)
      (and (ssort.split-one? Files "split_1_1" 6)
        (and (ssort.split-one? Files "split_2" 6)
             (ssort.split-one? Files "split_2_1" 6)))))

(define ssort.triple
  [alias B [cons [var X] [cons [var Y] [var L]]]] -> [B X Y L]
  [cons [var X] [cons [var Y] [var L]]] -> [missing X Y L]
  _ -> missing)

(define ssort.one-cons
  [cons [var Z] [nil]] -> Z
  _ -> missing)

(define ssort.return-view?
  Node Expected ->
    (and (= (sr.get Node "kind") "return")
      (let Values (sr.array (sr.get Node "values"))
        (and (= (length Values) 1) (= (ssort.view (hd Values)) Expected)))))

(define ssort.call-view?
  Node Name Expected ->
    (and (ssort.local? Node Name (length Expected))
         (= (map (function ssort.view) (ssort.args Node)) Expected)))

(define ssort.sort1-step?
  Pats Node ->
    (let Kind (sr.get Node "kind")
      (if (= Kind "raise") true
        (if (= Kind "remote_call")
          (ssort.demand (and (ssort.remote? Node "Erlang.lists" "reverse")
                             (= (ssort.view (ssort.at Pats 1)) [nil]))
            "sort_1 reverse")
          (if (= Kind "local_call")
            (let Name (sr.get Node "name")
                 Args (ssort.args Node)
                 List (if (= Name "sort_1") (ssort.at Args 1) (ssort.at Args 2))
              (if (element? Name ["sort_1" "split_1" "split_2"])
                (ssort.shorter? (ssort.at Pats 1) List Name)
                (ssort.note "sort_1 call")))
            (ssort.note "sort_1 body"))))))

(define ssort.sort1-walk
  Free [Case | More] Pending ->
    (let Pats (ssort.pats Case)
         Kinds (ssort.kinds Pats)
         Guard (ssort.resolved-guard Case)
         Facts (ssort.clause-facts [] Kinds Pending Guard)
         Raw (sr.get Case "body")
         Body (ssort.final Raw)
      (and (ssort.guard-sound? Guard Facts true)
        (and (ssort.denied-sound? Kinds Pending Facts)
          (and (ssort.sort1-step? Pats Body)
            (and (ssort.elements-held? Pats Free Raw)
                 (ssort.sort1-walk Free More [[Kinds Guard] | Pending]))))))
  _ [] _ -> true)

(define ssort.sort1-ok?
  Files ->
    (let Found (ssort.fn-cases Files "sort_1" 3)
      (if (= Found false) false
        (let Cases (ssort.at Found 2)
             Free (ssort.free-of Files "sort_1" 3)
          (if (= (length Cases) 5) (ssort.sort1-walk Free Cases [])
            (ssort.note "sort_1 count"))))))

(define ssort.arm-facts
  Inherited Case Pending ->
    (let Pats (ssort.pats Case)
         Kinds (ssort.kinds Pats)
         Guard (ssort.resolved-guard Case)
      [(ssort.clause-facts Inherited Kinds Pending Guard) Kinds Guard]))

(define ssort.consistent?
  A B Facts -> (not (ssort.contradicts? (ssort.el A) (ssort.el B) Facts)))

(define ssort.blocked?
  A B Facts -> (ssort.contradicts? (ssort.el A) (ssort.el B) Facts))

(define ssort.arm-clause
  asc 0 Case Facts [B X Y _] _ ->
    (ssort.demand (and (= (ssort.view (hd (ssort.pats Case))) [nil])
                    (and (ssort.returns-binder? (sr.get Case "body") B)
                         (ssort.need-dec true X Y Facts "pair")))
      "sort pair")
  asc 1 Case Facts [B X Y _] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.returns-binder? (sr.get Case "body") B)
          (and (ssort.need-dec true Y Z Facts "chain")
            (and (ssort.need-dec true X Z Facts "trans")
                 (ssort.consistent? Y Z Facts)))))
        "sort chain"))
  asc 2 Case Facts [_ X Y _] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.return-view? (sr.get Case "body")
               [cons [var X] [cons [var Z] [cons [var Y] [nil]]]])
          (and (ssort.need-dec true X Z Facts "xz")
            (and (ssort.need-dec true Z Y Facts "swap")
                 (ssort.blocked? Y Z Facts)))))
        "sort perm"))
  asc 3 Case Facts [_ X Y _] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.return-view? (sr.get Case "body")
               [cons [var Z] [cons [var X] [cons [var Y] [nil]]]])
          (and (ssort.need-dec true Z X Facts "zx")
            (and (ssort.need-dec true X Y Facts "xy")
                 (ssort.blocked? X Z Facts)))))
        "sort perm3"))
  asc 4 Case Facts [_ X Y L] Big ->
    (ssort.demand (and (ssort.call-view? (ssort.final (sr.get Case "body")) "sort_1"
                        [[var Y] [var L] [cons [var X] [nil]]])
                    (and (ssort.need-dec true X Y Facts "eqrun")
                         (ssort.shorter? Big (ssort.at (ssort.args (ssort.final (sr.get Case "body"))) 1)
                           "sort_1")))
      "sort equals")
  asc 5 Case Facts [_ X Y L] Big ->
    (let Body (ssort.final (sr.get Case "body"))
      (ssort.demand (and (ssort.call-view? Body "split_1"
                          [[var X] [var Y] [var L] [nil] [nil]])
                      (and (ssort.need-dec true X Y Facts "asc")
                        (and (ssort.consistent? X Y Facts)
                             (ssort.shorter? Big (ssort.at (ssort.args Body) 2) "split_1"))))
        "sort split"))
  desc 0 Case Facts [_ X Y _] _ ->
    (ssort.demand (and (= (ssort.view (hd (ssort.pats Case))) [nil])
                    (and (ssort.return-view? (sr.get Case "body")
                           [cons [var Y] [cons [var X] [nil]]])
                         (ssort.need-dec true Y X Facts "swap")))
      "sort desc pair")
  desc 1 Case Facts [_ X Y L] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.return-view? (sr.get Case "body")
               [cons [var Y] [cons [var X] [var L]]])
          (and (ssort.need-dec true Y X Facts "yx")
               (ssort.need-dec true X Z Facts "xz"))))
        "sort desc3"))
  desc 2 Case Facts [_ X Y _] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.return-view? (sr.get Case "body")
               [cons [var Y] [cons [var Z] [cons [var X] [nil]]]])
          (and (ssort.need-dec true Y Z Facts "yz")
            (and (ssort.need-dec true Z X Facts "zx")
                 (ssort.blocked? X Z Facts)))))
        "sort desc perm"))
  desc 3 Case Facts [_ X Y _] _ ->
    (let Z (ssort.one-cons (ssort.view (hd (ssort.pats Case))))
      (ssort.demand (and (not (= Z missing))
        (and (ssort.return-view? (sr.get Case "body")
               [cons [var Z] [cons [var Y] [cons [var X] [nil]]]])
          (and (ssort.need-dec true Z Y Facts "zy")
            (and (ssort.need-dec true Y X Facts "yx")
                 (ssort.blocked? Y Z Facts)))))
        "sort desc perm3"))
  desc 4 Case Facts [_ X Y L] Big ->
    (let Body (ssort.final (sr.get Case "body"))
      (ssort.demand (and (ssort.call-view? Body "split_2"
                          [[var X] [var Y] [var L] [nil] [nil]])
                      (and (ssort.need-dec true Y X Facts "desc")
                           (ssort.shorter? Big (ssort.at (ssort.args Body) 2) "split_2")))
        "sort split2"))
  _ _ _ _ _ _ -> (ssort.note "sort arm"))

(define ssort.arm-walk
  _ _ _ _ [] _ _ -> true
  Mode Big Triple Inherited [Case | More] Pending Index ->
    (let Packed (ssort.arm-facts Inherited Case Pending)
         Facts (hd Packed)
         Kinds (hd (tl Packed))
         Guard (hd (tl (tl Packed)))
      (if (not (and (ssort.guard-sound? Guard Facts true)
                    (ssort.denied-sound? Kinds Pending Facts)))
        false
        (and (ssort.arm-clause Mode Index Case Facts Triple Big)
             (ssort.arm-walk Mode Big Triple Inherited More [[Kinds Guard] | Pending] (+ Index 1))))))

(define ssort.outer-arm?
  Mode Case Inherited ->
    (let Body (sr.get Case "body")
         Triple (ssort.triple (ssort.view (hd (ssort.pats Case))))
      (if (or (= Triple missing) (not (= (sr.get Body "kind") "match")))
        (ssort.note "sort outer")
        (let Cases (sr.array (sr.get Body "cases"))
             Wanted (if (= Mode asc) 6 5)
          (if (= (length Cases) Wanted)
            (ssort.arm-walk Mode (hd (ssort.pats Case)) Triple Inherited Cases [] 0)
            (ssort.note "sort inner"))))))

(define ssort.sort-id?
  Case ->
    (let View (ssort.view (hd (ssort.pats Case)))
      (if (= (hd View) alias)
        (ssort.demand (ssort.returns-binder? (sr.get Case "body") (hd (tl View))) "sort id")
        (ssort.note "sort id"))))

(define ssort.sort-ok?
  Files ->
    (let Found (ssort.fn-cases Files "sort" 1)
      (if (= Found false) false
        (let Cases (ssort.at Found 2)
          (if (= (length Cases) 5)
            (let Asc (ssort.resolved-guard (ssort.at Cases 0))
                 AscFacts (ssort.add-guard Asc [] true)
                 Triple (ssort.triple (ssort.view (hd (ssort.pats (ssort.at Cases 0)))))
                 X (hd (tl Triple))
                 Y (hd (tl (tl Triple)))
                 DescFacts (ssort.add-guard ["=<" (ssort.el X) (ssort.el Y)] [] false)
              (and (ssort.guard-sound? Asc AscFacts true)
                (and (ssort.outer-arm? asc (ssort.at Cases 0) AscFacts)
                  (and (ssort.need-dec false X Y DescFacts "complement")
                    (and (ssort.need-dec true Y X DescFacts "complement swap")
                      (and (ssort.outer-arm? desc (ssort.at Cases 1) DescFacts)
                        (and (ssort.sort-id? (ssort.at Cases 2))
                          (and (ssort.sort-id? (ssort.at Cases 3))
                               (ssort.raise-body? (ssort.at Cases 4))))))))))
            (ssort.note "sort count"))))))

(define ssort.unknown-not-ordered?
  -> (= (ssort.dec [el [str "p"]] [el [str "q"]] []) unknown))

(define ssort.swap-checked?
  -> (let Facts [(ssort.fact-not [el [str "p"]] [el [str "q"]])]
       (and (= (ssort.dec [el [str "q"]] [el [str "p"]] Facts) true)
            (= (ssort.dec [el [str "p"]] [el [str "q"]] Facts) false))))

(define ssort.trans-checked?
  -> (let Facts [(ssort.fact-le [el [str "a"]] [el [str "b"]])
                 (ssort.fact-le [el [str "b"]] [el [str "c"]])]
       (and (= (ssort.dec [el [str "a"]] [el [str "c"]] Facts) true)
            (= (ssort.dec [el [str "c"]] [el [str "a"]] Facts) unknown))))

(define ssort.rev-involution?
  -> (= (ssort.norm [rev [rev [var [str "demo"]]]] [] 6) [var [str "demo"]]))

(define ssort.order-ok?
  -> (and (ssort.unknown-not-ordered?)
       (and (ssort.swap-checked?)
         (and (ssort.trans-checked?) (ssort.rev-involution?)))))

(define ssort.binder-is?
  Node Binder ->
    (and (= (sr.get Node "kind") "var") (= (sr.binder Node) Binder)))

(define ssort.same-vars?
  [] [] -> true
  [Arg | Args] [Param | Params] ->
    (and (ssort.binder-is? Arg (sr.binder Param)) (ssort.same-vars? Args Params))
  _ _ -> false)

(define ssort.eq-binders?
  Node A B ->
    (and (ssort.remote? Node "Erlang.erlang" "=:=")
      (let Args (ssort.args Node)
        (and (= (length Args) 2)
          (or (and (ssort.binder-is? (hd Args) A) (ssort.binder-is? (hd (tl Args)) B))
              (and (ssort.binder-is? (hd Args) B) (ssort.binder-is? (hd (tl Args)) A)))))))

(define ssort.local-var?
  Node Name Binder ->
    (and (ssort.local? Node Name 1) (ssort.binder-is? (hd (ssort.args Node)) Binder)))

(define ssort.remote-sort?
  Node Module Param ->
    (and (ssort.remote? Node Module "sort")
      (and (= (length (ssort.args Node)) 1)
           (ssort.binder-is? (hd (ssort.args Node)) (sr.binder Param)))))

(define ssort.mult-pair?
  Node Result List Value ->
    (and (= (sr.get Node "kind") "bind")
      (let A (sr.binder (hd (sr.array (sr.get Node "vars"))))
           Comp (sr.get Node "computation")
           Rest (sr.get Node "body")
        (and (ssort.local? Comp "multiplicity" 2)
          (and (ssort.binder-is? (hd (ssort.args Comp)) Result)
            (and (ssort.binder-is? (hd (tl (ssort.args Comp))) Value)
              (and (= (sr.get Rest "kind") "bind")
                (let B (sr.binder (hd (sr.array (sr.get Rest "vars"))))
                     Comp2 (sr.get Rest "computation")
                  (and (ssort.local? Comp2 "multiplicity" 2)
                    (and (ssort.binder-is? (hd (ssort.args Comp2)) List)
                      (and (ssort.binder-is? (hd (tl (ssort.args Comp2))) Value)
                           (ssort.eq-binders? (sr.get Rest "body") A B))))))))))))

(define ssort.idempotent?
  Node Module Result ->
    (and (= (sr.get Node "kind") "bind")
      (let Fresh (sr.binder (hd (sr.array (sr.get Node "vars"))))
           Comp (sr.get Node "computation")
        (and (ssort.remote? Comp Module "sort")
          (and (= (length (ssort.args Comp)) 1)
            (and (ssort.binder-is? (hd (ssort.args Comp)) Result)
                 (ssort.eq-binders? (sr.get Node "body") Fresh Result)))))))

(define ssort.contract-body?
  Node Module Params ->
    (and (= (sr.get Node "kind") "bind")
      (let Result (sr.binder (hd (sr.array (sr.get Node "vars"))))
           List (sr.binder (hd Params))
           Value (sr.binder (hd (tl Params)))
           Body (sr.get Node "body")
        (and (ssort.remote-sort? (sr.get Node "computation") Module (hd Params))
          (and (= (sr.get Body "kind") "andalso")
            (let Left (sr.get Body "left")
                 Right (sr.get Body "right")
              (and (= (sr.get Left "kind") "andalso")
                (and (ssort.local-var? (sr.get Left "left") "sorted" Result)
                  (and (ssort.mult-pair? (sr.get Left "right") Result List Value)
                       (ssort.idempotent? Right Module Result))))))))))

(define ssort.sorted-clause?
  Case ->
    (let Pat (hd (ssort.pats Case))
         Body (sr.get Case "body")
      (and (= (sr.get Pat "kind") "cons")
        (and (= (sr.get (sr.get Pat "tail") "kind") "alias")
          (let Alias (sr.get Pat "tail")
               Inner (sr.get Alias "pattern")
               Left (sr.binder (sr.get Pat "head"))
               Right (sr.binder (sr.get Inner "head"))
               Whole (sr.binder (sr.get Alias "var"))
            (and (= (sr.get Inner "kind") "cons")
              (and (= (sr.get Body "kind") "andalso")
                (and (ssort.remote? (sr.get Body "left") "Erlang.erlang" "=<")
                  (and (ssort.binder-is? (hd (ssort.args (sr.get Body "left"))) Left)
                    (and (ssort.binder-is? (hd (tl (ssort.args (sr.get Body "left")))) Right)
                         (ssort.local-var? (sr.get Body "right") "sorted" Whole)))))))))))

(define ssort.sorted-ok?
  Files Module ->
    (let Def (sr.find-def [Module "sorted" 1] (sr.defs Files))
      (if (= Def missing) (ssort.note "sorted missing")
        (let Body (sr.get Def "body")
             Cases (if (= (sr.get Body "kind") "match") (sr.array (sr.get Body "cases")) [])
          (if (and (= (length Cases) 4)
                (and (sj.list-predicate-nil-case? (hd Cases))
                  (and (ssort.singleton-sorted? (hd (tl Cases)))
                    (and (ssort.sorted-clause? (hd (tl (tl Cases))))
                         (ssort.raise-body? (hd (tl (tl (tl Cases)))))))))
            true (ssort.note "sorted"))))))

(define ssort.singleton-sorted?
  Case ->
    (let Pats (ssort.pats Case)
         Pat (hd Pats)
      (and (= (length Pats) 1)
        (and (= (sr.get Pat "kind") "cons")
          (and (= (sr.get (sr.get Pat "tail") "kind") "nil")
            (and (= (sr.get-or Case "guard" missing) missing)
                 (sj.return-atom? (sr.get Case "body") "true")))))))

(define ssort.zero-one?
  Node ->
    (and (= (sr.get Node "kind") "bind")
      (let Comp (sr.get Node "computation")
           Body (sr.get Node "body")
        (and (ssort.remote? Comp "Erlang.erlang" "=:=")
          (and (= (sr.get Body "kind") "match")
            (let Cases (sr.array (sr.get Body "cases"))
              (and (= (length Cases) 2)
                (and (ssort.atom-int? (hd Cases) "false" "0")
                     (ssort.atom-int? (hd (tl Cases)) "true" "1")))))))))

(define ssort.atom-int?
  Case Atom Value ->
    (let Pat (hd (ssort.pats Case))
         Ret (hd (sr.array (sr.get (sr.get Case "body") "values")))
      (and (= (sr.get Pat "kind") "atom")
        (and (= (sr.get Pat "value") Atom)
          (and (= (sr.get (sr.get Case "body") "kind") "return")
            (and (= (sr.get Ret "kind") "integer")
                 (= (sr.integer (sr.get Ret "value")) Value)))))))

(define ssort.plus-binders?
  Node A B ->
    (and (ssort.remote? Node "Erlang.erlang" "+")
      (let Args (ssort.args Node)
        (and (= (length Args) 2)
          (or (and (ssort.binder-is? (hd Args) A) (ssort.binder-is? (hd (tl Args)) B))
              (and (ssort.binder-is? (hd Args) B) (ssort.binder-is? (hd (tl Args)) A)))))))

(define ssort.mult-cons?
  Case Value ->
    (let Pat (hd (ssort.pats Case))
         Body (sr.get Case "body")
      (and (= (sr.get Pat "kind") "cons")
        (and (= (sr.get Body "kind") "bind")
          (and (ssort.zero-one? (sr.get Body "computation"))
            (let Rest (sr.get Body "body")
                 Tail (sr.binder (sr.get Pat "tail"))
                 Count (sr.binder (hd (sr.array (sr.get Body "vars"))))
              (and (= (sr.get Rest "kind") "bind")
                (let Recur (sr.binder (hd (sr.array (sr.get Rest "vars"))))
                     Comp (sr.get Rest "computation")
                  (and (ssort.local? Comp "multiplicity" 2)
                    (and (ssort.binder-is? (hd (ssort.args Comp)) Tail)
                      (and (ssort.binder-is? (hd (tl (ssort.args Comp))) Value)
                        (ssort.plus-binders? (sr.get Rest "body") Count Recur))))))))))))

(define ssort.mult-ok?
  Files Module ->
    (let Def (sr.find-def [Module "multiplicity" 2] (sr.defs Files))
      (if (= Def missing) (ssort.note "multiplicity missing")
        (let Body (sr.get Def "body")
             Params (sr.array (sr.get Def "params"))
             Cases (if (= (sr.get Body "kind") "match") (sr.array (sr.get Body "cases")) [])
          (if (and (= (length Cases) 3)
                (and (ssort.zero-return? (hd Cases))
                  (and (ssort.mult-cons? (hd (tl Cases)) (sr.binder (hd (tl Params))))
                       (ssort.raise-body? (hd (tl (tl Cases)))))))
            true (ssort.note "multiplicity"))))))

(define ssort.zero-return?
  Case ->
    (let Pat (hd (ssort.pats Case))
         Ret (hd (sr.array (sr.get (sr.get Case "body") "values")))
      (and (= (sr.get Pat "kind") "nil")
        (and (= (sr.get (sr.get Case "body") "kind") "return")
          (and (= (sr.get Ret "kind") "integer")
               (= (sr.integer (sr.get Ret "value")) "0"))))))

(define ssort.list-predicate?
  Files Module Name ->
    (let Def (sr.find-def [Module Name 1] (sr.defs Files))
      (if (= Def missing) (ssort.note "proper_list missing")
        (let Body (sr.get Def "body")
          (if (not (= (sr.get Body "kind") "match")) (ssort.note "proper_list")
            (let Cases (sr.array (sr.get Body "cases"))
                 Exprs (sr.array (sr.get Body "expressions"))
                 Params (sr.array (sr.get Def "params"))
              (if (and (= (length Cases) 3)
                    (and (= (length Exprs) 1)
                      (and (sj.var-node? (hd Exprs) (sr.binder (hd Params)))
                        (and (sj.list-predicate-nil-case? (hd Cases))
                          (and (sj.list-predicate-cons-case? (hd (tl Cases)) Name)
                               (sj.list-predicate-other-case? (hd (tl (tl Cases)))))))))
                true (ssort.note "proper_list"))))))))

(define ssort.requires-ok?
  Files Module Def ->
    (let Body (sr.get Def "body")
         Params (sr.array (sr.get Def "params"))
      (if (and (= (sr.get Body "kind") "local_call")
            (and (= (sr.get Body "name") "proper_list")
              (and (= (length (ssort.args Body)) 1)
                   (ssort.binder-is? (hd (ssort.args Body)) (sr.binder (hd Params))))))
        (ssort.list-predicate? Files Module "proper_list")
        (ssort.note "requires"))))

(define ssort.ensures-ok?
  Files Module Def ->
    (let Body (sr.get Def "body")
         Params (sr.array (sr.get Def "params"))
      (if (not (= (sr.get Body "kind") "andalso")) (ssort.note "ensures")
        (and (ssort.contract-call? Files Module (sr.get Body "left") "sort_contract" "Erlang.lists" Params)
          (and (ssort.contract-call? Files Module (sr.get Body "right") "enum_sort_contract" "Elixir.Enum" Params)
            (and (ssort.sorted-ok? Files Module) (ssort.mult-ok? Files Module)))))))

(define ssort.contract-call?
  Files Module Node Name Remote Params ->
    (if (not (and (= (sr.get Node "kind") "local_call")
               (and (= (sr.get Node "name") Name)
                    (ssort.same-vars? (ssort.args Node) Params))))
      (ssort.note Name)
      (let Def (sr.find-def [Module Name 2] (sr.defs Files))
        (if (= Def missing) (ssort.note Name)
          (ssort.demand (ssort.contract-body? (sr.get Def "body") Remote
                          (sr.array (sr.get Def "params")))
            Name)))))

(define ssort.enum-ok?
  Files ->
    (let One (sr.find-def ["Elixir.Enum" "sort" 1] (sr.defs Files))
         Two (sr.find-def ["Elixir.Enum" "sort" 2] (sr.defs Files))
      (if (or (= One missing) (= Two missing)) (ssort.note "enum sort")
        (and (ssort.demand (= (sr.get (sr.get Two "body") "kind") "cutoff") "enum cutoff")
          (and (ssort.enum-cases? One)
               (ssort.demand (and (= (st.builtin "Erlang.erlang" "is_list" [[ev-nil]] [])
                                    [ok [ev-atom "true"]])
                                  (= (st.builtin "Erlang.erlang" "is_list"
                                       [[ev-cons [ev-atom "x"] [ev-nil]]] [])
                                    [ok [ev-atom "true"]]))
                      "is_list"))))))

(define ssort.enum-cases?
  Def ->
    (let Body (sr.get Def "body")
         Param (hd (sr.array (sr.get Def "params")))
      (if (not (= (sr.get Body "kind") "match")) (ssort.note "enum sort")
        (let Cases (sr.array (sr.get Body "cases"))
             Scrut (hd (sr.array (sr.get Body "expressions")))
          (if (and (= (length Cases) 2) (ssort.binder-is? Scrut (sr.binder Param)))
            (and (ssort.enum-list? (hd Cases)) (ssort.enum-other? (hd (tl Cases))))
            (ssort.note "enum sort"))))))

(define ssort.enum-list?
  Case ->
    (let Pat (hd (ssort.pats Case))
         Guard (sr.get-or Case "guard" missing)
         Body (sr.get Case "body")
      (ssort.demand (and (= (sr.get Pat "kind") "var")
        (and (ssort.remote? Guard "Erlang.erlang" "is_list")
          (and (ssort.remote? Body "Erlang.lists" "sort")
            (and (= (length (ssort.args Body)) 1)
                 (ssort.binder-is? (hd (ssort.args Body)) (sr.binder Pat))))))
        "enum list")))

(define ssort.enum-other?
  Case ->
    (let Body (sr.get Case "body")
      (ssort.demand (and (= (sr.get-or Case "guard" missing) missing)
                      (and (= (sr.get Body "kind") "local_call")
                           (= (sr.get Body "name") "sort")))
        "enum other")))

(define ssort.contract-ok?
  Files RM RN EM EN ->
    (let Req (sr.find-def [RM RN 2] (sr.defs Files))
         Ens (sr.find-def [EM EN 2] (sr.defs Files))
      (if (or (= Req missing) (= Ens missing)) (ssort.note "law")
        (and (ssort.requires-ok? Files RM Req)
          (and (ssort.ensures-ok? Files EM Ens) (ssort.enum-ok? Files))))))

(define ssort.cert?
  Files RM RN EM EN ->
    (and (ssort.order-ok?)
      (and (ssort.contract-ok? Files RM RN EM EN)
        (and (ssort.merge-family? Files)
          (and (ssort.sched-ok? Files)
            (and (ssort.split-ok? Files)
              (and (ssort.sort1-ok? Files) (ssort.sort-ok? Files))))))))

(define ssort.prove
  Files RM RN EM EN Args ->
    (let Cleared (set *ssort-reason* "")
      (trap-error (and (= (length Args) 2) (ssort.cert? Files RM RN EM EN))
        (/. Error false))))

(define ssort.part
  Name Ok -> (if Ok ok (let Reason (value *ssort-reason*) [Name (if (= Reason "") failed Reason)])))
