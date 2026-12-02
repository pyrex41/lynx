\\ A bounded sequential evaluator. The dictionary is explicit and local to one
\\ helper run. A blocked computation is never an Erlang result or a proof.
\\ Scan validated source metadata rather than trusting law helper purity: a
\\ request containing an effectful call must never enter pure proof rules.
(define ss.effectful?
  [jo Fields] -> (or (= (sr.get-or [jo Fields] "purity" missing) "sequential")
                    (ss.effectful-fields? Fields))
  [ja Values] -> (ss.effectful-values? Values)
  _ -> false)
(define ss.effectful-fields?
  [] -> false
  [[_ Value] | More] -> (or (ss.effectful? Value) (ss.effectful-fields? More)))
(define ss.effectful-values?
  [] -> false
  [Value | More] -> (or (ss.effectful? Value) (ss.effectful-values? More)))
(define ss.effectful-files?
  [] -> false
  [File | More] -> (or (ss.effectful? File) (ss.effectful-files? More)))

\\ Exact comparison may be undecided for symbolic terms; never guess whether
\\ two keys alias. The successful paths agree with Term.equalExact.
(define ss.lookup
  _ [] -> [found [ev-atom "undefined"]]
  Key [[Stored Value] | More] ->
    (ss.lookup-status (sr.equal Key Stored [] true) Key Value More))
(define ss.lookup-status
  yes _ Value _ -> [found Value]
  no Key _ More -> (ss.lookup Key More)
  _ _ _ _ -> unknown)
(define ss.remove
  _ [] -> [found []]
  Key [[Stored Value] | More] ->
    (ss.remove-status (sr.equal Key Stored [] true) Key Stored Value More))
(define ss.remove-status
  yes Key _ _ More -> (ss.remove Key More)
  no Key Stored Value More -> (ss.remove-cons (ss.remove Key More) Stored Value)
  _ _ _ _ _ -> unknown)
(define ss.remove-cons
  [found Rest] Key Value -> [found [[Key Value] | Rest]]
  _ _ _ -> unknown)
(define ss.entries
  [] -> [ev-nil]
  [[Key Value] | More] -> [ev-cons [ev-tuple [Key Value]] (ss.entries More)])
(define ss.keys
  [] -> [ev-nil]
  [[Key _] | More] -> [ev-cons Key (ss.keys More)])
(define ss.keys-with-value
  _ [] -> [found [ev-nil]]
  Value [[Key Stored] | More] ->
    (ss.keys-with-value-match (sr.equal Value Stored [] true) Key Value More))
(define ss.keys-with-value-match
  yes Key Value More -> (ss.prepend-key (ss.keys-with-value Value More) Key)
  no _ Value More -> (ss.keys-with-value Value More)
  _ _ _ _ -> unknown)
(define ss.prepend-key
  [found Keys] Key -> [found [ev-cons Key Keys]]
  _ _ -> unknown)
(define ss.dictionary
  "get" [] State -> [ok (ss.entries State) State]
  "get" [Key] State -> (ss.get-result (ss.lookup Key State) State)
  "get_keys" [] State -> [ok (ss.keys State) State]
  "get_keys" [Value] State -> (ss.get-result (ss.keys-with-value Value State) State)
  "put" [Key Value] State -> (ss.put-result (ss.lookup Key State) (ss.remove Key State) Key Value)
  "erase" [] State -> [ok (ss.entries State) []]
  "erase" [Key] State -> (ss.erase-result (ss.lookup Key State) (ss.remove Key State))
  _ _ _ -> [blocked "unsupported sequential primitive"])
(define ss.get-result
  [found Value] State -> [ok Value State]
  _ _ -> [blocked "dictionary key equality is undecided"])
(define ss.put-result
  [found Old] [found Rest] Key Value -> [ok Old [[Key Value] | Rest]]
  _ _ _ _ -> [blocked "dictionary key equality is undecided"])
(define ss.erase-result
  [found Old] [found Rest] -> [ok Old Rest]
  _ _ -> [blocked "dictionary key equality is undecided"])

(define ss.result
  [ok Value] State -> [ok Value State]
  [error Class Reason] State -> [error Class Reason State]
  Other _ -> Other)
(define ss.request
  "self" [] State -> [ok [ev-pid "root"] State]
  "make_ref" [] [sequential Dictionary Counter Stage Index Context] ->
    (let Next (st.decimal-increment Counter)
      [ok [ev-reference Next] [sequential Dictionary Next Stage Index Context]])
  Name Args [sequential Dictionary Counter Stage Index Context] ->
    (ss.save-dictionary (ss.dictionary Name Args Dictionary) (ss.enumerates? Name Args)
      Counter Stage Index Context))

(define ss.enumerates?
  "get" [] -> true
  "erase" [] -> true
  "get_keys" _ -> true
  _ _ -> false)

(define ss.save-dictionary
  [ok Value Dictionary] false Counter Stage Index Context ->
    [ok Value [sequential Dictionary Counter Stage Index Context]]
  [ok Value Dictionary] true Counter Stage Index Context ->
    (ss.enumeration Value [dictionary-order Stage Index] Context
      [sequential Dictionary Counter Stage (+ Index 1) Context])
  Other _ _ _ _ _ -> Other)

\\ OTP leaves enumeration order unspecified. Search branches select a
\\ permutation for each observation. A plain evaluation can determine only
\\ an empty or singleton result.
(define ss.enumeration
  [ev-cons First [ev-cons Second Rest]] Key Context State ->
    (ss.selected-enumeration (st.map-order-assignment Key Context)
      [ev-cons First [ev-cons Second Rest]] Key Context State)
  Value _ _ State -> [ok Value State])
(define ss.selected-enumeration
  missing Value Key Context _ ->
    (if (st.map-order-search? Context) [need-map-order Key (ss.enumeration-values Value)]
      [blocked "dictionary enumeration order is unspecified"])
  Values _ _ _ State -> [ok (ss.list-from-values Values) State])
(define ss.enumeration-values
  [ev-nil] -> []
  [ev-cons Value Tail] -> [Value | (ss.enumeration-values Tail)])
(define ss.list-from-values
  [] -> [ev-nil]
  [Value | More] -> [ev-cons Value (ss.list-from-values More)])

(define ss.call
  _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Files Module Name Args State Fuel ->
    (if (ss.primitive? Module Name (length Args)) (ss.request Name Args State)
      (if (sr.runtime-builtin? Module Name (length Args))
        (ss.runtime-call Files Module Name Args State Fuel)
        (let Def (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Def "params")) Args)
          (ss.eval (sr.get Def "body") Env Files Module State (- Fuel 1))))))
(define ss.runtime-call
  Files "Erlang.erlang" Name Args State Fuel ->
    (let Context (ss.context State)
      (if (sr.named-dispatch? Name (length Args))
        (if (sr.apply-dispatch? Context) (ss.named-call Files Name Args State Fuel Context)
          [blocked "explicit dynamic calls require a checked dispatcher"])
        (ss.result (sr.builtin Name Args Context) State)))
  Files "Erlang.maps" "fold" [Function Init [ev-map Pairs]] State Fuel ->
    (if (= (sr.function-arity Function) "3")
      (ss.map-fold Files Function Init (ss.ordered-map-pairs Pairs (st.visible Pairs) State) State Fuel)
      (ss.result (sr.map-fold Files Function Init [ev-map Pairs] (ss.context State) Fuel) State))
  Files "Erlang.maps" "fold" [Function Init Input] State Fuel ->
    (ss.result (sr.map-fold Files Function Init Input (ss.context State) Fuel) State)
  Files "Erlang.maps" "filter" [Predicate [ev-map Pairs]] State Fuel ->
    (if (= (sr.function-arity Predicate) "2")
      (ss.map-filter Files Predicate (ss.ordered-map-pairs Pairs (st.visible Pairs) State) [] State Fuel)
      (ss.result (sr.map-filter Files Predicate [ev-map Pairs] (ss.context State) Fuel) State))
  Files "Erlang.maps" "filter" [Predicate Input] State Fuel ->
    (ss.result (sr.map-filter Files Predicate Input (ss.context State) Fuel) State)
  Files "Erlang.maps" "intersect_with" [Combiner Left Right] State Fuel ->
    (ss.map-combine "intersect_with" Files Combiner Left Right State Fuel)
  Files "Erlang.maps" "merge_with" [Combiner Left Right] State Fuel ->
    (ss.map-combine "merge_with" Files Combiner Left Right State Fuel)
  _ Module Name Args State _ -> (ss.result (st.builtin Module Name Args (ss.context State)) State))
(define ss.ordered-map-pairs
  _ unknown _ -> [blocked "symbolic map key comparison is undecided"]
  _ [visible []] _ -> [ordered []]
  _ [visible [Pair]] _ -> [ordered [Pair]]
  Pairs [visible Visible] State ->
    (let Context (ss.context State)
         Selection (st.map-order-assignment Pairs Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Pairs Visible]
          [blocked "map callback order is unspecified"])
        [ordered Selection])))
(define ss.map-callback
  _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Files Function Args State Fuel ->
    (if (= (sr.function-external Function) jfalse)
      (ss.dispatch Files Function Args State (- Fuel 1))
      [blocked "external maps callbacks are unsupported"]))
(define ss.map-fold
  _ _ Acc [ordered []] State _ -> [ok Acc State]
  Files Function Acc [ordered [[Key Value] | More]] State Fuel ->
    (ss.map-fold-after (ss.map-callback Files Function [Key Value Acc] State Fuel)
      Files Function More (- Fuel 1))
  _ _ _ Failure _ _ -> Failure)
(define ss.map-fold-after
  [ok Acc State] Files Function More Fuel ->
    (ss.map-fold Files Function Acc [ordered More] State Fuel)
  Result _ _ _ _ -> Result)
(define ss.map-filter
  _ _ [ordered []] Kept State _ -> [ok [ev-map (reverse Kept)] State]
  Files Predicate [ordered [[Key Value] | More]] Kept State Fuel ->
    (ss.map-filter-after (ss.map-callback Files Predicate [Key Value] State Fuel)
      Files Predicate [Key Value] More Kept (- Fuel 1))
  _ _ Failure _ _ _ -> Failure)
(define ss.map-filter-after
  [ok [ev-atom "true"] State] Files Predicate Pair More Kept Fuel ->
    (ss.map-filter Files Predicate [ordered More] [Pair | Kept] State Fuel)
  [ok [ev-atom "false"] State] Files Predicate _ More Kept Fuel ->
    (ss.map-filter Files Predicate [ordered More] Kept State Fuel)
  [ok Other State] _ _ _ _ _ _ ->
    [error "error" [ev-tuple [[ev-atom "case_clause"] Other]] State]
  Failure _ _ _ _ _ _ -> Failure)

\\ OTP can iterate either operand, depending on map sizes. Only shared
\\ keys invoke callbacks. Enumerate their orders independently of ordinary
\\ map enumeration, and add unmatched merge entries without dispatching.
(define ss.map-combine
  "intersect_with" Files Combiner [ev-map Left] [ev-map Right] State Fuel ->
    (ss.map-combine-prepare "intersect_with" Files Combiner Left Right []
      (ss.map-combine-plan "intersect_with" (st.visible Left) Right (ss.context State)) State Fuel)
    where (= (sr.function-arity Combiner) "3")
  "merge_with" Files Combiner [ev-map Left] [ev-map Right] State Fuel ->
    (ss.map-combine-prepare "merge_with" Files Combiner Left Right Left
      (ss.map-combine-plan "merge_with" (st.visible Right) Left (ss.context State)) State Fuel)
    where (= (sr.function-arity Combiner) "3")
  "intersect_with" Files Combiner Left Right State Fuel ->
    (ss.result (sr.map-intersect-with Files Combiner Left Right (ss.context State) Fuel) State)
  "merge_with" Files Combiner Left Right State Fuel ->
    (ss.result (sr.map-merge-with Files Combiner Left Right (ss.context State) Fuel) State))
(define ss.map-combine-plan
  _ unknown _ _ -> unknown
  Operation [visible Visible] Other Context ->
    (ss.map-combine-plan-pairs Operation Visible Other Context [] []))
(define ss.map-combine-plan-pairs
  _ [] _ _ Calls Extra -> [plan (reverse Calls) (reverse Extra)]
  Operation [[Key Value] | More] Other Context Calls Extra ->
    (ss.map-combine-plan-entry Operation (st.map-find Key Other Context)
      [Key Value] More Other Context Calls Extra))
(define ss.map-combine-plan-entry
  _ unknown _ _ _ _ _ _ -> unknown
  "intersect_with" absent _ More Other Context Calls Extra ->
    (ss.map-combine-plan-pairs "intersect_with" More Other Context Calls Extra)
  "merge_with" absent Pair More Other Context Calls Extra ->
    (ss.map-combine-plan-pairs "merge_with" More Other Context Calls [Pair | Extra])
  "intersect_with" [found Right] [Key Left] More Other Context Calls Extra ->
    (ss.map-combine-plan-pairs "intersect_with" More Other Context [[Key Left Right] | Calls] Extra)
  "merge_with" [found Left] [Key Right] More Other Context Calls Extra ->
    (ss.map-combine-plan-pairs "merge_with" More Other Context [[Key Left Right] | Calls] Extra))
(define ss.map-combine-prepare
  _ _ _ _ _ _ unknown _ _ -> [blocked "symbolic map key comparison is undecided"]
  Operation Files Combiner Left Right Base [plan Calls Extra] State Fuel ->
    (ss.map-combine-pairs Files Combiner (append Extra Base)
      (ss.ordered-map-pairs [map-combine-order Operation Left Right] [visible Calls] State)
      [] State Fuel))
(define ss.map-combine-pairs
  _ _ Base [ordered []] Acc State _ ->
    [ok [ev-map (append (reverse Acc) Base)] State]
  Files Combiner Base [ordered [[Key Left Right] | More]] Acc State Fuel ->
    (ss.map-combine-after (ss.map-callback Files Combiner [Key Left Right] State Fuel)
      Files Combiner Key Base More Acc (- Fuel 1))
  _ _ _ Failure _ _ _ -> Failure)
(define ss.map-combine-after
  [ok Value State] Files Combiner Key Base More Acc Fuel ->
    (ss.map-combine-pairs Files Combiner Base [ordered More] [[Key Value] | Acc] State Fuel)
  Failure _ _ _ _ _ _ _ -> Failure)

(define ss.context
  [sequential _ _ _ _ Context] -> Context)
(define ss.named-call
  Files "apply" [Function Arguments] State Fuel Context ->
    (ss.apply-args Files [ok Function] (sr.collect-arguments Arguments Context []) State Fuel)
  Files "apply" [[ev-atom Module] [ev-atom Name] Arguments] State Fuel Context ->
    (ss.apply-named Files Module Name (sr.collect-arguments Arguments Context []) State Fuel)
  Files Name Args State Fuel Context -> (ss.result (sr.named-dispatch Files Name Args Context Fuel) State))
(define ss.apply-named
  Files Module Name [arguments Args] State Fuel ->
    (ss.apply-args Files (sr.named-function Files Module Name (sn.small-decimal (length Args)))
      [arguments Args] State Fuel)
  _ _ _ Failure State _ -> (ss.result Failure State))
(define ss.apply-args
  Files [ok Function] [arguments Args] State Fuel -> (ss.dispatch Files Function Args State Fuel)
  _ [ok _] Result State _ -> (ss.result Result State)
  _ Failure _ State _ -> (ss.result Failure State))

(define ss.dispatch
  Files Function Args State Fuel ->
    (if (sr.apply-dispatch? (ss.context State))
      (ss.checked-dispatch Files Function Args State Fuel (ss.context State))
      [blocked "sequential function calls require a checked dispatcher"]))
(define ss.checked-dispatch
  Files [ev-function External Module Name Arity Captures] Args State Fuel Context ->
    (let Entry (st.find-fun-entry Module Name Arity Files)
      (if (and (not (= Entry missing))
               (and (ss.effectful-descriptor? Entry Context)
                    (= Arity (st.count-decimal (length Args) "0"))))
        (ss.effectful-entry Files Entry Captures Args State Fuel)
        (ss.result (sr.dynamic-call Files [ev-function External Module Name Arity Captures]
          Args Context Fuel) State)))
  Files Function Args State Fuel Context -> (ss.result (sr.dynamic-call Files Function Args Context Fuel) State))
\\ The frontend raises a dispatching definition's level to the table's
\\ dispatcher purity, including definitions with no direct state operations.
(define ss.effectful-descriptor?
  Descriptor Context ->
    (or (= (sr.get Descriptor "purity") "sequential")
        (and (= (sr.get-or Descriptor "dispatches" jfalse) jtrue)
             (element? [sequential-dispatch] Context))))
\\ Every sequential table entry enters ss.eval, which spends fuel even for a
\\ direct call. Therefore a successful closed run uses at most the initial
\\ fuel in nested dispatcher levels. The callback shares the caller's state.
(define ss.effectful-entry
  Files Entry Captures Args State Fuel ->
    (let Body (sr.get Entry "body")
         Module (sr.get Body "module")
         Name (sr.get Body "name")
         Params (sr.array (sr.get Entry "captures"))
         Target (sr.lookup-def Files Module Name (length (sr.array (sr.get Body "args"))))
         Context (ss.context State)
         Dispatches (sr.get-or Target "dispatches" jfalse)
         Imported (sr.require (st.imported? Files "Erlang.program" Module) "callback target is not imported")
      (if (and (element? [sequential-dispatch] Context)
               (and (= (length Params) (length Captures))
                    (and (ss.effectful-descriptor? Target Context)
                         (and (= (sr.get Target "purity") (sr.get Body "purity"))
                              (and (= Dispatches (sr.get-or Body "dispatches" jfalse))
                                   (= Dispatches (sr.get-or Entry "dispatches" jfalse)))))))
        (let Env (append (sr.environment Params Captures)
                         (sr.environment (sr.array (sr.get Entry "args")) Args))
          (ss.eval Body Env Files Module State Fuel))
        [blocked "sequential callback requires a checked source target"])))
(define ss.eval
  _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Node Env Files Module State Fuel ->
    (ss.eval-kind (sr.get Node "kind") Node Env Files Module State (- Fuel 1)))
(define ss.eval-kind
  "return" Node Env _ _ State _ ->
    (ss.result (sc.eval-return (sr.eval-values (sr.array (sr.get Node "values")) Env)) State)
  "raise" Node Env _ _ State _ ->
    [error (sr.get Node "class") (sr.eval-value (sr.get Node "reason") Env) State]
  "local_call" Node Env Files Module State Fuel ->
    (ss.call Files Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) State Fuel)
  "remote_call" Node Env Files _ State Fuel ->
    (ss.call Files (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) State Fuel)
  "fun_call" Node Env Files _ State Fuel ->
    (ss.dispatch Files (sr.eval-value (sr.get Node "function") Env)
      (sr.eval-values (sr.array (sr.get Node "args")) Env) State Fuel)
  "match" Node Env Files Module State Fuel ->
    (ss.cases (sr.array (sr.get Node "cases"))
      (sr.eval-values (sr.array (sr.get Node "expressions")) Env)
      Env Files Module State Fuel)
  "try" Node Env Files Module State Fuel ->
    (ss.after-try (ss.eval (sr.get Node "computation") Env Files Module State Fuel)
      Node Env Files Module Fuel)
  "andalso" Node Env Files Module State Fuel ->
    (ss.short (ss.eval (sr.get Node "left") Env Files Module State Fuel)
      "and" Node Env Files Module Fuel)
  "orelse" Node Env Files Module State Fuel ->
    (ss.short (ss.eval (sr.get Node "left") Env Files Module State Fuel)
      "or" Node Env Files Module Fuel)
  "stacktrace" Node Env _ _ State _ ->
    (ss.result (sc.stacktrace (sr.eval-value (sr.get Node "exception") Env)) State)
  "reraise" Node Env _ _ State _ ->
    (ss.result (sc.reraise (sr.eval-value (sr.get Node "exception") Env)
                           (sr.eval-value (sr.get Node "reason") Env)) State)
  "raise_dynamic" Node Env _ _ State _ ->
    (ss.result (sc.dynamic-error (sr.eval-value (sr.get Node "class") Env)
                                (sr.eval-value (sr.get Node "reason") Env)) State)
  "in" Node Env _ _ State _ ->
    (ss.result (sc.member (sr.eval-value (sr.get Node "value") Env)
      (sr.eval-values (sr.array (sr.get Node "elements")) Env) []) State)
  "bitstring_constructor" Node Env _ _ State _ ->
    (ss.result (sc.eval-bitstring-constructor (sr.array (sr.get Node "segments")) Env) State)
  "bind" Node Env Files Module State Fuel ->
    (ss.after-bind (ss.eval (sr.get Node "computation") Env Files Module State Fuel)
      Node Env Files Module Fuel)
  _ _ _ _ _ _ _ -> [blocked "unsupported sequential control computation"])
(define ss.after-bind
  [ok Value State] Node Env Files Module Fuel ->
    (ss.eval (sr.get Node "body")
      (sr.bind-value (hd (sr.array (sr.get Node "vars"))) Value Env)
      Files Module State Fuel)
  Result _ _ _ _ _ -> Result)
\\ Only the protected computation is caught. Its final dictionary is passed to
\\ either continuation, including when it returned by raising.
(define ss.after-try
  [ok Value State] Node Env Files Module Fuel ->
    (ss.eval (sr.get Node "body")
      (sr.bind-value (hd (sr.array (sr.get Node "vars"))) Value Env)
      Files Module State Fuel)
  [error Class Reason State] Node Env Files Module Fuel ->
    (let EV (sr.array (sr.get Node "exception_vars"))
         C [ev-atom Class]
         E [ev-exception Class Reason]
         Bindings (if (= (length EV) 3)
           [[(sr.binder (hd EV)) C] [(sr.binder (hd (tl EV))) Reason]
            [(sr.binder (hd (tl (tl EV)))) E]]
           [[(sr.binder (hd EV)) C] [(sr.binder (hd (tl EV))) Reason]])
      (ss.eval (sr.get Node "handler") (append Bindings Env) Files Module State Fuel))
  Result _ _ _ _ _ -> Result)

\\ A guard falls through on an ordinary exception or a non-true value, with
\\ every dictionary update retained. An undecided result and exhausted fuel
\\ remain blocked and cannot select a later clause.
(define ss.cases
  _ _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  [] _ _ _ _ _ _ -> [blocked "no translated case applies"]
  [Case | More] Values Env Files Module State Fuel ->
    (ss.after-case (sr.match-patterns (sr.array (sr.get Case "patterns")) Values
                                     (sc.pattern-match-context Env []))
      Case More Values Env Files Module State (- Fuel 1)))
(define ss.after-case
  [matched Bindings] Case More Values Env Files Module State Fuel ->
    (let CaseEnv (append Bindings Env)
         Guard (sr.get-or Case "guard" missing)
      (if (= Guard missing)
        (ss.eval (sr.get Case "body") CaseEnv Files Module State Fuel)
        (ss.after-guard (ss.eval Guard CaseEnv Files Module State Fuel)
          Case More Values CaseEnv Env Files Module Fuel)))
  no _ More Values Env Files Module State Fuel ->
    (ss.cases More Values Env Files Module State Fuel)
  _ _ _ _ _ _ _ _ _ -> [blocked "earlier pattern is undecidable"])
(define ss.after-guard
  [ok [ev-atom "true"] State] Case _ _ CaseEnv _ Files Module Fuel ->
    (ss.eval (sr.get Case "body") CaseEnv Files Module State Fuel)
  [ok [ev-var _] _] _ _ _ _ _ _ _ _ -> [blocked "guard result is undecided"]
  [ok [ev-exception _ _] _] _ _ _ _ _ _ _ _ -> [blocked "guard result is undecided"]
  [ok _ State] _ More Values _ Env Files Module Fuel ->
    (ss.cases More Values Env Files Module State Fuel)
  [error _ _ State] _ More Values _ Env Files Module Fuel ->
    (ss.cases More Values Env Files Module State Fuel)
  Result _ _ _ _ _ _ _ _ -> Result)

(define ss.short
  [ok Value State] Op Node Env Files Module Fuel ->
    (let Truth (sc.truth [ok Value])
      (if (= Truth (if (= Op "and") yes no))
        (ss.eval (sr.get Node "right") Env Files Module State Fuel)
        (if (= Truth (if (= Op "and") no yes))
          [ok [ev-atom (if (= Op "and") "false" "true")] State]
          (if (= Truth badbool)
            (ss.result (sc.badbool-error Op Value (sr.get-or Node "badbool" jfalse)) State)
            [blocked "short-circuit left operand undecided"]))))
  Result _ _ _ _ _ _ -> Result)

(define ss.outcome
  [ok Value _] -> [ok Value]
  [error Class Reason _] -> [error Class Reason]
  Other -> Other)
(define ss.helper
  Files Helper -> (ss.helper-orders Files Helper deterministic []))
(define ss.helper-orders
  Files [Module Name] Stage Context ->
    (ss.outcome (ss.call Files Module Name [] [sequential [] "0" Stage 0 Context] 1000)))
