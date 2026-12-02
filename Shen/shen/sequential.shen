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
(define ss.call
  _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Files Module Name Args State Fuel ->
    (if (ss.primitive? Module Name (length Args)) (ss.dictionary Name Args State)
      (if (sr.runtime-builtin? Module Name (length Args))
        (ss.result (if (= Module "Erlang.erlang") (sr.builtin Name Args [])
                      (st.builtin Module Name Args [])) State)
        (let Def (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Def "params")) Args)
          (ss.eval (sr.get Def "body") Env Files Module State (- Fuel 1))))))
(define ss.eval
  _ _ _ _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Node Env Files Module State Fuel ->
    (ss.eval-kind (sr.get Node "kind") Node Env Files Module State (- Fuel 1)))
(define ss.eval-kind
  "return" Node Env _ _ State _ ->
    [ok (sr.eval-value (hd (sr.array (sr.get Node "values"))) Env) State]
  "raise" Node Env _ _ State _ ->
    [error (sr.get Node "class") (sr.eval-value (sr.get Node "reason") Env) State]
  "local_call" Node Env Files Module State Fuel ->
    (ss.call Files Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) State Fuel)
  "remote_call" Node Env Files _ State Fuel ->
    (ss.call Files (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) State Fuel)
  "bind" Node Env Files Module State Fuel ->
    (ss.after-bind (ss.eval (sr.get Node "computation") Env Files Module State Fuel)
      Node Env Files Module Fuel)
  _ _ _ _ _ _ _ -> [blocked "unsupported sequential control computation"])
(define ss.after-bind
  [ok Value State] Node Env Files Module Fuel ->
    (ss.eval (sr.get Node "body")
      [[(sr.binder (hd (sr.array (sr.get Node "vars")))) Value] | Env]
      Files Module State Fuel)
  Result _ _ _ _ _ -> Result)
(define ss.outcome
  [ok Value _] -> [ok Value]
  [error Class Reason _] -> [error Class Reason]
  Other -> Other)
(define ss.helper
  Files [Module Name] -> (ss.outcome (ss.call Files Module Name [] [] 1000)))
