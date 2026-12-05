\\ Certificate that lists:sort follows split and merge at a smaller measure.
\\ Order edges come only from checked =< facts, closed under transitivity and
\\ swap. A true edge that would prove a checked false comparison is denied.
\\ An unknown comparison is not used as an order.

(define ssort.note
  Reason -> (let Unused (set *ssort-reason* Reason) false))

(define ssort.fact-le
  A B -> [returns "Erlang.erlang" "=<" [A B] [ev-atom "true"]])

(define ssort.fact-not
  A B -> [returns "Erlang.erlang" "=<" [A B] [ev-atom "false"]])

(define ssort.false-pairs
  [] -> []
  [[returns "Erlang.erlang" "=<" [A B] [ev-atom "false"]] | More] ->
    [[A B] | (ssort.false-pairs More)]
  [_ | More] -> (ssort.false-pairs More))

(define ssort.contradicts-loop
  [] _ _ _ -> false
  [[X Y] | More] A B Facts ->
    (if (sn.le-proved? X Y [(ssort.fact-le A B) | Facts]) true
      (ssort.contradicts-loop More A B Facts)))

(define ssort.contradicts?
  A B Facts -> (ssort.contradicts-loop (ssort.false-pairs Facts) A B Facts))

(define ssort.dec
  A A _ -> true
  A B Facts ->
    (let Proved (sn.le-proved? A B Facts)
         Denied (or (sn.le-false-fact? A B Facts) (ssort.contradicts? A B Facts))
      (if (and Proved Denied) unknown
        (if Proved true (if Denied false unknown)))))

(define ssort.side
  asc true -> true
  asc false -> false
  asc _ -> unknown
  desc true -> false
  desc false -> true
  desc _ -> unknown)

(define ssort.env-get
  Name [[Name Value] | _] -> Value
  Name [_ | More] -> (ssort.env-get Name More)
  _ [] -> missing)

(define ssort.env-put
  Name Value Env -> [[Name Value] | Env])

(define ssort.depth
  "merge2_1" -> [1 0 1 1]
  "rmerge2_1" -> [1 0 1 1]
  "merge2_2" -> [1 0 1 1 0]
  "rmerge2_2" -> [1 0 1 1 0]
  "merge3_1" -> [1 1 0 1 0 1]
  "rmerge3_1" -> [1 1 0 1 0 1]
  "merge3_2" -> [1 0 1 1 0 1]
  "rmerge3_2" -> [1 0 1 1 0 1]
  "merge3_12_3" -> [1 0 0 1 1 1]
  "merge3_21_3" -> [1 0 0 1 1 1]
  "rmerge3_12_3" -> [1 0 0 1 1 1]
  "rmerge3_21_3" -> [1 0 0 1 1 1]
  _ -> missing)

(define ssort.direction
  "merge2_1" -> asc
  "merge2_2" -> asc
  "merge3_1" -> asc
  "merge3_2" -> asc
  "merge3_12_3" -> asc
  "merge3_21_3" -> asc
  "rmerge2_1" -> desc
  "rmerge2_2" -> desc
  "rmerge3_1" -> desc
  "rmerge3_2" -> desc
  "rmerge3_12_3" -> desc
  "rmerge3_21_3" -> desc
  _ -> missing)

\\ A merge worker recurses only to a strictly smaller measure. The mode is
\\ the number of lists still being merged, so handing the remainder of a
\\ three-way merge to a two-way worker decreases it, and a call inside the
\\ same mode must consume a cons from one of its inputs.
(define ssort.merge-mode
  "merge2_1" -> 2
  "merge2_2" -> 2
  "rmerge2_1" -> 2
  "rmerge2_2" -> 2
  "merge3_1" -> 3
  "merge3_2" -> 3
  "merge3_12_3" -> 3
  "merge3_21_3" -> 3
  "rmerge3_1" -> 3
  "rmerge3_2" -> 3
  "rmerge3_12_3" -> 3
  "rmerge3_21_3" -> 3
  _ -> missing)

\\ The inputs that are consumed, by parameter position. The accumulator and
\\ the held heads are not part of the measure.
(define ssort.inputs
  "merge2_1" -> [0 2]
  "merge2_2" -> [0 2]
  "rmerge2_1" -> [0 2]
  "rmerge2_2" -> [0 2]
  "merge3_1" -> [0 3 5]
  "merge3_2" -> [0 3 5]
  "merge3_12_3" -> [0 3 5]
  "merge3_21_3" -> [0 3 5]
  "rmerge3_1" -> [0 3 5]
  "rmerge3_2" -> [0 3 5]
  "rmerge3_12_3" -> [0 3 5]
  "rmerge3_21_3" -> [0 3 5]
  _ -> missing)

\\ Number of cons cells visible in a skeleton value.
(define ssort.vlen
  missing -> 0
  [nil] -> 0
  [cons _ Tail] -> (+ 1 (ssort.vlen Tail))
  _ -> 0)

(define ssort.sum-vlen
  _ [] -> 0
  Values [Index | More] ->
    (+ (ssort.vlen (ssort.at Values Index)) (ssort.sum-vlen Values More)))

(define ssort.measure
  Name Values ->
    (let Mode (ssort.merge-mode Name)
         Positions (ssort.inputs Name)
      (if (or (= Mode missing) (= Positions missing) (= Values missing)) missing
        [Mode (ssort.sum-vlen Values Positions)])))

(define ssort.measure<
  [ModeA TotalA] [ModeB TotalB] ->
    (if (< ModeA ModeB) true
      (if (= ModeA ModeB) (< TotalA TotalB) false))
  _ _ -> false)

(define ssort.calls-ok?
  Name Current Node Env ->
    (let Kind (sr.get Node "kind")
      (if (= Kind "local_call")
        (let Callee (sr.get Node "name")
             Depths (ssort.depth Callee)
             Args (if (= Depths missing) missing
                    (ssort.exprs (sr.array (sr.get Node "args")) Env Depths))
             Next (if (= Args missing) missing (ssort.measure Callee Args))
          (if (= Next missing) true
            (if (ssort.measure< Next Current) true
              (ssort.note (cn Name " recursive call " Callee)))))
        (if (= Kind "bind")
          (let Vars (sr.array (sr.get Node "vars"))
               Value (ssort.code (sr.get Node "computation") Env)
            (if (or (= Value missing) (not (= (length Vars) 1))) true
              (ssort.calls-ok? Name Current (sr.get Node "body")
                (ssort.env-put (ssort.binder (hd Vars)) Value Env))))
          true))))

(define ssort.rec-calls-ok?
  Name Params Node Env ->
    (let Current (ssort.measure Name (ssort.param-values Params Env))
      (if (= Current missing) true
        (ssort.calls-ok? Name Current Node Env))))

(define ssort.norm
  E _ Fuel -> E where (<= Fuel 0)
  [app A B] Facts Fuel ->
    (ssort.norm-app (ssort.norm A Facts (- Fuel 1))
                    (ssort.norm B Facts (- Fuel 1)) Facts (- Fuel 1))
  [rev A] Facts Fuel ->
    (ssort.norm-rev (ssort.norm A Facts (- Fuel 1)) Facts (- Fuel 1))
  [merge D A B] Facts Fuel ->
    (ssort.norm-merge D (ssort.norm A Facts (- Fuel 1))
                        (ssort.norm B Facts (- Fuel 1)) Facts (- Fuel 1))
  [cons H T] Facts Fuel -> [cons H (ssort.norm T Facts (- Fuel 1))]
  E _ _ -> E)

(define ssort.norm-app
  [nil] B _ _ -> B
  A [nil] _ _ -> A
  [cons H T] B Facts Fuel -> [cons H (ssort.norm [app T B] Facts Fuel)]
  [app A B] C Facts Fuel -> (ssort.norm [app A [app B C]] Facts Fuel)
  [rev [cons H T]] B Facts Fuel ->
    (ssort.norm [app [rev T] [app [cons H [nil]] B]] Facts Fuel)
  A B _ _ -> [app A B])

(define ssort.norm-rev
  [nil] _ _ -> [nil]
  [rev A] _ _ -> A
  [cons H T] Facts Fuel -> (ssort.norm [app [rev T] [cons H [nil]]] Facts Fuel)
  [app A B] Facts Fuel -> (ssort.norm [app [rev B] [rev A]] Facts Fuel)
  A _ _ -> [rev A])

(define ssort.take-left?
  D H1 H2 H3 Facts ->
    (if (= D asc)
      (and (= (ssort.dec H1 H2 Facts) true) (= (ssort.dec H1 H3 Facts) true))
      (and (= (ssort.dec H1 H2 Facts) false) (= (ssort.dec H1 H3 Facts) false))))

(define ssort.norm-merge
  _ [nil] B _ _ -> B
  _ A [nil] _ _ -> A
  D [cons H1 T1] [cons H2 T2] Facts Fuel ->
    (let Side (ssort.side D (ssort.dec H1 H2 Facts))
      (if (= Side true)
        (ssort.norm [cons H1 [merge D T1 [cons H2 T2]]] Facts Fuel)
        (if (= Side false)
          (ssort.norm [cons H2 [merge D [cons H1 T1] T2]] Facts Fuel)
          [merge D [cons H1 T1] [cons H2 T2]])))
  D [cons H1 T1] [merge D2 [cons H2 T2] [cons H3 T3]] Facts Fuel ->
    (if (and (= D D2) (ssort.take-left? D H1 H2 H3 Facts))
      (ssort.norm [cons H1 [merge D T1 [merge D2 [cons H2 T2] [cons H3 T3]]]] Facts Fuel)
      [merge D [cons H1 T1] [merge D2 [cons H2 T2] [cons H3 T3]]])
  D [merge D2 [cons H1 T1] [cons H2 T2]] [cons H3 T3] Facts Fuel ->
    (if (and (= D D2) (ssort.take-left? D H1 H2 H3 Facts))
      (ssort.norm [cons H1 [merge D [merge D2 T1 [cons H2 T2]] [cons H3 T3]]] Facts Fuel)
      (if (and (= D D2) (ssort.take-left? D H3 H1 H2 Facts))
        (ssort.norm [cons H3 [merge D [merge D2 [cons H1 T1] [cons H2 T2]] T3]] Facts Fuel)
        [merge D [merge D2 [cons H1 T1] [cons H2 T2]] [cons H3 T3]]))
  D A B _ _ -> [merge D A B])

(define ssort.bind
  Pat Value Env -> (ssort.bind-kind (sr.get Pat "kind") Pat Value Env))

(define ssort.bind-kind
  "var" Pat Value Env -> (ssort.env-put (sr.binder Pat) Value Env)
  "wildcard" _ _ Env -> Env
  "alias" Pat Value Env ->
    (ssort.bind (sr.get Pat "pattern") Value
      (ssort.env-put (sr.binder (sr.get Pat "var")) Value Env))
  "nil" _ [nil] Env -> Env
  "nil" _ _ _ -> failed
  "cons" Pat [cons Head Tail] Env ->
    (let Env2 (ssort.bind (sr.get Pat "head") Head Env)
      (if (= Env2 failed) failed (ssort.bind (sr.get Pat "tail") Tail Env2)))
  _ _ _ _ -> failed)

(define ssort.skeleton
  Pat Depth -> (ssort.skeleton-kind (sr.get Pat "kind") Pat Depth))

(define ssort.skeleton-kind
  "var" Pat 0 -> [el (sr.binder Pat)]
  "var" Pat _ -> [var (sr.binder Pat)]
  "alias" Pat Depth -> (ssort.skeleton (sr.get Pat "pattern") Depth)
  "nil" _ _ -> [nil]
  "cons" Pat Depth ->
    [cons (ssort.skeleton (sr.get Pat "head") (- Depth 1))
          (ssort.skeleton (sr.get Pat "tail") Depth)]
  _ _ _ -> [bad-skeleton])

(define ssort.param-env
  [] [] -> []
  [Name | Names] [0 | Depths] ->
    [[Name [el Name]] | (ssort.param-env Names Depths)]
  [Name | Names] [_ | Depths] ->
    [[Name [var Name]] | (ssort.param-env Names Depths)])

(define ssort.select-holds?
  "merge3_12_3" -> true
  "rmerge3_12_3" -> true
  _ -> false)

(define ssort.entry-facts
  Name Params ->
    (if (element? Name ["merge3_12_3" "merge3_21_3" "rmerge3_12_3" "rmerge3_21_3"])
      (let H1 [el (hd (tl Params))]
           H2 [el (hd (tl (tl Params)))]
        (if (ssort.select-holds? Name) [(ssort.fact-le H1 H2)] [(ssort.fact-not H1 H2)]))
      []))

(define ssort.model
  "merge2_1" [Xs H Ys Acc] D -> [app [rev [merge D Xs [cons H Ys]]] Acc]
  "rmerge2_1" Args D -> (ssort.model "merge2_1" Args D)
  "merge2_2" [Xs Prev Ys Acc H] D ->
    [app [rev [merge D [cons H Xs] Ys]] [cons Prev Acc]]
  "rmerge2_2" Args D -> (ssort.model "merge2_2" Args D)
  "merge3_1" [T1 M H2 T2 H3 T3] D ->
    [app [rev [merge D [merge D T1 [cons H2 T2]] [cons H3 T3]]] M]
  "rmerge3_1" Args D -> (ssort.model "merge3_1" Args D)
  "merge3_2" [T1 H1 M Ys H3 T3] D ->
    [app [rev [merge D [merge D [cons H1 T1] Ys] [cons H3 T3]]] M]
  "rmerge3_2" Args D -> (ssort.model "merge3_2" Args D)
  "merge3_12_3" [T1 H1 H2 T2 M T3] D ->
    [app [rev [merge D [merge D [cons H1 T1] [cons H2 T2]] T3]] M]
  "merge3_21_3" Args D -> (ssort.model "merge3_12_3" Args D)
  "rmerge3_12_3" Args D -> (ssort.model "merge3_12_3" Args D)
  "rmerge3_21_3" Args D -> (ssort.model "merge3_12_3" Args D)
  _ _ _ -> missing)

(define ssort.expr
  Node Env Depth -> (ssort.expr-kind (sr.get Node "kind") Node Env Depth))

(define ssort.expr-kind
  "nil" _ _ Depth -> [nil] where (>= Depth 1)
  "var" Node Env _ -> (ssort.env-get (sr.binder Node) Env)
  "cons" Node Env Depth ->
    (let Head (ssort.expr (sr.get Node "head") Env (- Depth 1))
         Tail (ssort.expr (sr.get Node "tail") Env Depth)
      (if (or (= Head missing) (= Tail missing)) missing [cons Head Tail]))
    where (>= Depth 1)
  _ _ _ _ -> missing)

(define ssort.exprs
  [] _ [] -> []
  [Node | Nodes] Env [Depth | Depths] ->
    (let Value (ssort.expr Node Env Depth)
         Rest (ssort.exprs Nodes Env Depths)
      (if (or (= Value missing) (= Rest missing)) missing [Value | Rest])))

(define ssort.code
  Node Env -> (ssort.code-kind (sr.get Node "kind") Node Env))

(define ssort.code-kind
  "raise" _ _ -> raise
  "return" Node Env ->
    (let Values (sr.array (sr.get Node "values"))
      (if (= (length Values) 1) (ssort.expr (hd Values) Env 1) missing))
  "remote_call" Node Env ->
    (if (and (= (sr.get Node "module") "Erlang.lists") (= (sr.get Node "name") "reverse"))
      (let Args (ssort.exprs (sr.array (sr.get Node "args")) Env [1 1])
        (if (= Args missing) missing [app [rev (hd Args)] (hd (tl Args))]))
      missing)
  "local_call" Node Env ->
    (let Name (sr.get Node "name")
         Depths (ssort.depth Name)
         Direction (ssort.direction Name)
         Args (ssort.exprs (sr.array (sr.get Node "args")) Env Depths)
      (if (or (= Depths missing) (= Args missing)) missing
        (ssort.model Name Args Direction)))
  "bind" Node Env ->
    (let Vars (sr.array (sr.get Node "vars"))
         Value (ssort.code (sr.get Node "computation") Env)
      (if (or (= Value missing) (not (= (length Vars) 1))) missing
        (ssort.code (sr.get Node "body")
          (ssort.env-put (sr.binder (hd Vars)) Value Env))))
  _ _ _ -> missing)

(define ssort.guard
  missing -> none
  Node -> (ssort.guard-kind (sr.get Node "kind") Node))

(define ssort.guard-kind
  "remote_call" Node ->
    (let Name (sr.get Node "name")
         Args (sr.array (sr.get Node "args"))
      (if (and (= (sr.get Node "module") "Erlang.erlang")
               (and (= (length Args) 2) (element? Name ["=<" ">=" ">" "<" "=="])))
        [Name (sr.binder (hd Args)) (sr.binder (hd (tl Args)))]
        bad))
  _ _ -> bad)

(define ssort.elem
  Name Env ->
    (let Value (ssort.env-get Name Env)
      (if (= Value missing) [el Name]
        (if (= (hd Value) el) Value [el Name]))))

(define ssort.resolve
  none _ -> none
  [Op Left Right] Env -> [Op (ssort.elem Left Env) (ssort.elem Right Env)])

(define ssort.add-guard
  none Facts _ -> Facts
  ["=<" Left Right] Facts true -> [(ssort.fact-le Left Right) | Facts]
  ["=<" Left Right] Facts false -> [(ssort.fact-not Left Right) | Facts]
  [">=" Left Right] Facts true -> [(ssort.fact-le Right Left) | Facts]
  [">=" Left Right] Facts false -> [(ssort.fact-not Right Left) | Facts]
  [">" Left Right] Facts true -> [(ssort.fact-not Left Right) | Facts]
  [">" Left Right] Facts false -> [(ssort.fact-le Left Right) | Facts]
  ["<" Left Right] Facts true -> [(ssort.fact-not Right Left) | Facts]
  ["<" Left Right] Facts false -> [(ssort.fact-le Right Left) | Facts]
  ["==" Left Right] Facts true ->
    [(ssort.fact-le Left Right) | [(ssort.fact-le Right Left) | Facts]]
  ["==" _ _] Facts false -> Facts
  _ Facts _ -> Facts)

(define ssort.kinds
  [] -> []
  [Pat | More] -> [(sr.get Pat "kind") | (ssort.kinds More)])

(define ssort.complements
  _ [] _ Facts -> Facts
  Kinds [[Kinds Guard] | More] Env Facts ->
    (ssort.complements Kinds More Env (ssort.add-guard Guard Facts false))
  Kinds [_ | More] Env Facts ->
    (ssort.complements Kinds More Env Facts))

(define ssort.refine
  Pat Value Env -> (ssort.refine-kind (sr.get Pat "kind") Pat Value Env))

(define ssort.refine-kind
  "var" _ Value Env -> [Value Env]
  "nil" _ [var Name] Env -> [[nil] (ssort.env-put Name [nil] Env)]
  "nil" _ _ Env -> [[nil] Env]
  "cons" Pat [var Name] Env ->
    (let Target (ssort.skeleton Pat 1)
      [Target (ssort.env-put Name Target Env)])
  "alias" Pat [var Name] Env ->
    (let Target (ssort.skeleton Pat 1)
      [Target (ssort.env-put Name Target Env)])
  _ Pat Value Env -> [Value Env])

(define ssort.bind-pats
  [] [] Env -> Env
  [Pat | Pats] [Value | Values] Env ->
    (let Refined (ssort.refine Pat Value Env)
         Next (ssort.bind Pat (hd Refined) (hd (tl Refined)))
      (if (= Next failed) failed (ssort.bind-pats Pats Values Next))))

(define ssort.check-cases
  _ _ _ _ [] _ _ -> true
  Name Params Sexes Pending [Case | More] Env Facts ->
    (let Pats (sr.array (sr.get Case "patterns"))
         Kinds (ssort.kinds Pats)
      (if (not (= (length Pats) (length Sexes))) (ssort.note "pattern arity")
        (let Bound (ssort.bind-pats Pats Sexes Env)
          (if (= Bound failed) (ssort.note (cn Name " bind"))
            (let Guard (ssort.resolve (ssort.guard (sr.get-or Case "guard" missing)) Bound)
                 Facts2 (ssort.add-guard Guard (ssort.complements Kinds Pending Bound Facts) true)
              (and (ssort.check-node Name Params (sr.get Case "body") Bound Facts2)
                   (ssort.check-cases Name Params Sexes [[Kinds Guard] | Pending]
                     More Env Facts)))))))
  _ _ _ _ _ _ _ -> (ssort.note "cases"))

(define ssort.sexes
  [] _ -> []
  [Node | More] Env ->
    (if (= (sr.get Node "kind") "var")
      (let Value (ssort.env-get (sr.binder Node) Env)
        (if (= Value missing) missing [Value | (ssort.sexes More Env)]))
      missing))

(define ssort.param-values
  [] _ -> []
  [Name | More] Env ->
    (let Value (ssort.env-get Name Env)
      (if (= Value missing) missing [Value | (ssort.param-values More Env)])))

(define ssort.check-node
  Name Params Node Env Facts ->
    (if (= (sr.get Node "kind") "match")
      (let Sexes (ssort.sexes (sr.array (sr.get Node "expressions")) Env)
        (if (= Sexes missing) (ssort.note "scrutinee")
          (ssort.check-cases Name Params Sexes [] (sr.array (sr.get Node "cases")) Env Facts)))
      (if (= (sr.get Node "kind") "raise") true
        (if (not (ssort.rec-calls-ok? Name Params Node Env)) false
          (let Direction (ssort.direction Name)
               Goal (ssort.model Name (ssort.param-values Params Env) Direction)
               Code (ssort.code Node Env)
            (if (or (= Goal missing) (= Code missing))
              (ssort.note (cn Name " meaning"))
              (let Left (ssort.norm Code Facts 16)
                   Right (ssort.norm Goal Facts 16)
                (if (= Left Right) true (ssort.note (cn Name " model"))))))))))

(define ssort.merge-one?
  Files Name ->
    (let Depths (ssort.depth Name)
         Def (sr.lookup-def Files "Erlang.lists" Name (length Depths))
         Params (sr.binders (sr.array (sr.get Def "params")))
         Env (ssort.param-env Params Depths)
         Facts (ssort.entry-facts Name Params)
      (ssort.check-node Name Params (sr.get Def "body") Env Facts)))

(define ssort.merge-family?
  Files ->
    (and (ssort.merge-one? Files "merge2_1")
      (and (ssort.merge-one? Files "merge2_2")
        (and (ssort.merge-one? Files "rmerge2_1")
          (and (ssort.merge-one? Files "rmerge2_2")
            (and (ssort.merge-one? Files "merge3_1")
              (and (ssort.merge-one? Files "merge3_2")
                (and (ssort.merge-one? Files "merge3_12_3")
                  (and (ssort.merge-one? Files "merge3_21_3")
                    (and (ssort.merge-one? Files "rmerge3_1")
                      (and (ssort.merge-one? Files "rmerge3_2")
                        (and (ssort.merge-one? Files "rmerge3_12_3")
                             (ssort.merge-one? Files "rmerge3_21_3")))))))))))))

(define ssort.merge-report
  Files ->
    (let Cleared (set *ssort-reason* "")
         Ok (ssort.merge-family? Files)
      (if Ok ok (let Reason (value *ssort-reason*) (if (= Reason "") failed Reason)))))

\\ The scheduler, split and sort certificate continues in sort_pipeline.shen.
