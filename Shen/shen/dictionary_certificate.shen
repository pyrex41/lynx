\\ Recognition-only certificates for the dictionary roundtrip theorems.
\\ Inspect the translated AST without executing or symbolically evaluating it.

(define sd.dictionary-certificate?
  Files [Module Name] put_get ->
    (and (sd.no-erlang-shadow? Files)
         (sd.put-get? (sr.lookup-def Files Module Name 2)))
  Files [Module Name] erase_get ->
    (and (sd.no-erlang-shadow? Files)
         (sd.erase-get? (sr.lookup-def Files Module Name 1)))
  _ _ _ -> false)

\\ Lean resolves the fully spelled but relative Erlang.erlang reference
\\ inside the current namespace before falling back to the runtime module.
(define sd.erlang-shadow?
  ["g" "n" "a" "l" "r" "e" "." "g" "n" "a" "l" "r" "E" "." | _] -> true
  _ -> false)

(define sd.no-erlang-shadow?
  [] -> true
  [File | More] ->
    (and (not (sd.erlang-shadow? (reverse (explode (sr.get File "module")))))
         (sd.no-erlang-shadow? More)))

(define sd.put-get?
  Definition ->
    (let Params (sr.array (sr.get Definition "params"))
         Body (sr.get Definition "body")
      (and (sd.sequential-definition? Definition)
        (and (= (length Params) 2)
          (and (sd.wildcard-bind? Body)
            (and (sd.exact-call? (sr.get Body "computation") "put"
                                 [(hd Params) (hd (tl Params))] "sequential")
              (sd.get-equality? (sr.get Body "body") Params "var" (hd (tl Params))))))))
  _ -> false)

(define sd.erase-get?
  Definition ->
    (let Params (sr.array (sr.get Definition "params"))
         Body (sr.get Definition "body")
      (and (sd.sequential-definition? Definition)
        (and (= (length Params) 1)
          (and (sd.wildcard-bind? Body)
            (and (sd.exact-call? (sr.get Body "computation") "erase"
                                 [(hd Params)] "sequential")
              (sd.get-equality? (sr.get Body "body") Params "atom" "undefined"))))))
  _ -> false)

(define sd.sequential-definition?
  Definition -> (= (sr.get Definition "purity") "sequential"))

(define sd.wildcard-bind?
  Body ->
    (and (= (sr.get Body "kind") "bind")
      (let Vars (sr.array (sr.get Body "vars"))
        (and (= (length Vars) 1)
          (= (sr.get (hd Vars) "kind") "wildcard")))))

\\ The second bind must be precisely get(Key), followed by strict equality
\\ against the bound get result and the expected value.  Check the translator's
\\ sequential/pure annotations as part of the recognized shape.
(define sd.get-equality?
  Body Params ExpectedKind Expected ->
    (and (= (sr.get Body "kind") "bind")
      (let Vars (sr.array (sr.get Body "vars"))
        (and (= (length Vars) 1)
          (let Fresh (hd Vars)
            (and (= (sr.get Fresh "kind") "var")
              (and (sd.fresh-var? Fresh Params)
                (and (sd.exact-call? (sr.get Body "computation") "get"
                                     [(hd Params)] "sequential")
                  (sd.strict-equality? (sr.get Body "body") Fresh
                                       ExpectedKind Expected)))))))))

(define sd.strict-equality?
  Ast Fresh ExpectedKind Expected ->
    (and (sd.tag? Ast "remote_call" ["module" "name" "purity" "args"])
      (and (= (sr.get Ast "module") "Erlang.erlang")
        (and (= (sr.get Ast "name") "=:=")
          (and (= (sr.get Ast "purity") "pure")
            (sd.equality-args? (sr.array (sr.get Ast "args")) Fresh
                               ExpectedKind Expected)))))
  _ _ _ _ -> false)

(define sd.equality-args?
  [Actual ExpectedArg] Fresh ExpectedKind Expected ->
    (and (sd.same-var? Actual Fresh)
      (sd.expected-value? ExpectedArg ExpectedKind Expected))
  _ _ _ _ -> false)

(define sd.expected-value?
  Actual "var" Expected -> (sd.same-var? Actual Expected)
  Actual "atom" Expected ->
    (and (= (sr.get Actual "kind") "atom")
      (= (sr.get Actual "value") Expected))
  _ _ _ -> false)

(define sd.same-var?
  Actual Expected ->
    (and (= (sr.get Actual "kind") "var")
      (and (= (sr.get Expected "kind") "var")
        (= (sr.get Actual "name") (sr.get Expected "name"))))
  _ _ -> false)

(define sd.fresh-var?
  Fresh [] -> true
  Fresh [Param | More] ->
    (and (= (sr.get Param "kind") "var")
      (and (not (= (sr.get Fresh "name") (sr.get Param "name")))
        (sd.fresh-var? Fresh More)))
  _ _ -> false)

(define sd.exact-call?
  Ast Name Args Purity ->
    (and (sd.tag? Ast "remote_call" ["module" "name" "purity" "args"])
      (and (= (sr.get Ast "module") "Erlang.erlang")
        (and (= (sr.get Ast "name") Name)
          (and (= (sr.get Ast "purity") Purity)
            (sd.same-vars? (sr.array (sr.get Ast "args")) Args)))))
  _ _ _ _ -> false)

\\ JSON atom arguments carry an AST object, while input arguments are vars.
(define sd.same-vars?
  [] [] -> true
  [Actual | More] [Expected | Rest] ->
    (and (sd.same-var? Actual Expected)
      (sd.same-vars? More Rest))
  _ _ -> false)
