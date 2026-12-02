\\ Boolean operators from Lean/Lynx/Modules/Erlang/erlang/Guards.lean.
\\ Symbolic values are not assumed to be non-booleans. A blocked operation
\\ is not an Erlang exception and cannot discharge a vacuous law.

(define sb.builtin?
  "and" 2 -> true
  "or" 2 -> true
  "xor" 2 -> true
  "not" 1 -> true
  "/=" 2 -> true
  "=/=" 2 -> true
  _ _ -> false)

(define sb.boolean
  [ev-atom "true"] _ -> yes
  [ev-atom "false"] _ -> no
  Value Context ->
    (if (or (not (= (sr.shape Value) unknown))
            (= (sr.integer-status Value Context) yes)) invalid unknown))

(define sb.badarg
  -> [error "error" [ev-atom "badarg"]])

(define sb.not-result
  yes -> [ok [ev-atom "false"]]
  no -> [ok [ev-atom "true"]]
  invalid -> (sb.badarg)
  _ -> [blocked "symbolic boolean operation is undecided"])

(define sb.binary-result
  _ invalid _ -> (sb.badarg)
  _ _ invalid -> (sb.badarg)
  _ unknown _ -> [blocked "symbolic boolean operation is undecided"]
  _ _ unknown -> [blocked "symbolic boolean operation is undecided"]
  "and" yes yes -> [ok [ev-atom "true"]]
  "and" _ _ -> [ok [ev-atom "false"]]
  "or" no no -> [ok [ev-atom "false"]]
  "or" _ _ -> [ok [ev-atom "true"]]
  "xor" Left Right -> (sr.truth-result (if (= Left Right) no yes)))

(define sb.unequal
  yes -> [ok [ev-atom "false"]]
  no -> [ok [ev-atom "true"]]
  _ -> [blocked "symbolic predicate is undecided"])

(define sb.builtin
  "not" [Value] Context -> (sb.not-result (sb.boolean Value Context))
  "and" [Left Right] Context ->
    (sb.binary-result "and" (sb.boolean Left Context) (sb.boolean Right Context))
  "or" [Left Right] Context ->
    (sb.binary-result "or" (sb.boolean Left Context) (sb.boolean Right Context))
  "xor" [Left Right] Context ->
    (sb.binary-result "xor" (sb.boolean Left Context) (sb.boolean Right Context))
  "/=" [Left Right] Context -> (sb.unequal (sr.equal Left Right Context false))
  "=/=" [Left Right] Context -> (sb.unequal (sr.equal Left Right Context true))
  _ _ _ -> [blocked "unsupported boolean primitive"])
