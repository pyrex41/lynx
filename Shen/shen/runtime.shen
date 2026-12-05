\\ A conservative symbolic consumer of Lynx's original leanJ JSON IR.
\\ This is a backend runtime, not a new source language or a spec checker.
\\ Unknown variables range over ALL Lynx.Term constructors, including floats,
\\ maps, functions, and improper lists. Only the proof kernel may refine them.
\\ Supported code is pure and first order. Unsupported syntax is rejected;
\\ undecidable evaluation and finite evaluator fuel never count as errors.
\\ Erlang integer payloads remain decimal strings, never Shen host numbers.

(define sr.fail
  Message -> (simple-error (cn "lynx-shen runtime: " Message)))

(define sr.require
  true _ -> true
  _ Message -> (sr.fail Message))

(define sr.proper?
  [] -> true
  [_ | More] -> (sr.proper? More)
  _ -> false)

(define sr.unique?
  [] -> true
  [X | More] -> (and (not (element? X More)) (sr.unique? More))
  _ -> false)

(define sr.names?
  [] -> true
  [X | More] -> (and (string? X) (and (not (= X "")) (sr.names? More)))
  _ -> false)

(define sr.entries
  [jo Entries] -> Entries
  _ -> (sr.fail "expected a JSON object"))

(define sr.entry
  Key [[Key Value] | _] _ -> Value
  Key [_ | More] Default -> (sr.entry Key More Default)
  _ [] Default -> Default
  _ _ _ -> (sr.fail "malformed JSON object"))

(define sr.get-or
  Object Key Default -> (sr.entry Key (sr.entries Object) Default))

(define sr.required
  missing -> (sr.fail "required JSON field is absent")
  Value -> Value)

(define sr.get
  Object Key -> (sr.required (sr.get-or Object Key missing)))

(define sr.array
  [ja Values] -> (if (sr.proper? Values) Values (sr.fail "improper JSON array"))
  _ -> (sr.fail "expected a JSON array"))

(define sr.keys
  [] -> []
  [[Key _] | More] -> [Key | (sr.keys More)]
  _ -> (sr.fail "malformed JSON object entries"))

(define sr.allowed?
  [] _ -> true
  [Key | More] Allowed -> (and (element? Key Allowed) (sr.allowed? More Allowed)))

(define sr.fields!
  Object Allowed ->
    (let Keys (sr.keys (sr.entries Object))
      (sr.require (and (sr.names? Keys)
                       (and (sr.unique? Keys) (sr.allowed? Keys Allowed)))
                  "unknown, repeated, or invalid JSON field")))

(define sr.digits?
  "" -> true
  S -> (let N (string->n (pos S 0))
        (and (and (>= N 48) (<= N 57)) (sr.digits? (tlstr S)))))

(define sr.decimal?
  "" -> false
  (@s "-" Rest) -> (and (not (= Rest "")) (sr.digits? Rest))
  S -> (and (string? S) (sr.digits? S)))

(define sr.strip-zeroes
  "" -> "0"
  (@s "0" Rest) -> (sr.strip-zeroes Rest)
  S -> S)

(define sr.canonical-int
  (@s "-" Rest) ->
    (let Digits (sr.strip-zeroes Rest) (if (= Digits "0") "0" (cn "-" Digits)))
  S -> (sr.strip-zeroes S))

(define sr.integer
  [ji Text] ->
    (if (sr.decimal? Text) (sr.canonical-int Text) (sr.fail "invalid exact integer"))
  _ -> (sr.fail "integer node requires an exact JSON integer"))

(define sr.json-entries!
  [] -> true
  [[_ Value] | More] -> (and (sr.json! Value) (sr.json-entries! More))
  _ -> (sr.fail "malformed JSON object entries"))

(define sr.json-list!
  [] -> true
  [Value | More] -> (and (sr.json! Value) (sr.json-list! More))
  _ -> (sr.fail "malformed JSON array"))

(define sr.json!
  [jo Entries] ->
    (let Keys (sr.keys Entries)
         Valid (sr.require (and (sr.names? Keys) (sr.unique? Keys))
                           "invalid or duplicate JSON object key")
      (sr.json-entries! Entries))
  [ja Values] -> (sr.json-list! Values)
  [ji Text] -> (sr.require (sr.decimal? Text) "invalid exact JSON integer")
  jtrue -> true
  jfalse -> true
  jnull -> true
  String -> (if (string? String) true (sr.fail "unsupported JSON value")))

(define sr.files
  Request -> (sr.array (sr.get Request "files")))

\\ Numeric, textual and generated variable names have distinct namespaces.
\\ Keep source identifiers separate from proof variables.
(define sr.var-id
  [ji Text] -> [num (sr.integer [ji Text])]
  [jo [["generated" Index]]] ->
    (let Id (sr.integer Index)
         Natural (sr.require (sr.digits? Id) "generated variable index must be nonnegative")
      [generated Id])
  Name -> (if (string? Name) [str Name] (sr.fail "invalid source variable name")))

(define sr.binder
  Node ->
    (let Fields (sr.fields! Node ["kind" "name" "span"])
         Kind (sr.require (= (sr.get Node "kind") "var") "expected a variable binder")
      (sr.var-id (sr.get Node "name"))))

(define sr.binders
  [] -> []
  [Node | More] -> [(sr.binder Node) | (sr.binders More)])

\\ A Core wildcard binder discards its result and creates no lexical binding.
(define sr.binding-scope
  Node ->
    (if (= (sr.get Node "kind") "wildcard")
      (let Fields (sr.fields! Node ["kind" "span"]) [])
      [(sr.binder Node)]))
(define sr.bind-value
  Binder Value Env ->
    (if (= (sr.get Binder "kind") "wildcard") Env
      [[(sr.binder Binder) Value] | Env]))

(define sr.value!
  Node Env -> (sr.value-kind! (sr.get Node "kind") Node Env))

\\ Binder scopes are ordered. An exception token is not a Term, even if an
\\ outer ordinary binder with the same source identifier is still in scope.
(define sr.term-bound?
  _ [] -> false
  Id [Id | _] -> true
  Id [[Id [sc-exception-token]] | _] -> false
  Id [_ | More] -> (sr.term-bound? Id More))

(define sr.value-kind!
  "var" Node Env ->
    (let Id (sr.binder Node)
      (sr.require (sr.term-bound? Id Env) "unbound source variable or raw exception used as a term"))
  "integer" Node _ ->
    (let Fields (sr.fields! Node ["kind" "value" "span"])
         Integer (sr.integer (sr.get Node "value")) true)
  "atom" Node _ ->
    (let Fields (sr.fields! Node ["kind" "value" "span"])
      (sr.require (string? (sr.get Node "value")) "atom must have a string name"))
  "nil" Node _ -> (sr.fields! Node ["kind" "span"])
  "cons" Node Env ->
    (let Fields (sr.fields! Node ["kind" "head" "tail" "pooled" "span"])
      (and (sr.value! (sr.get Node "head") Env)
           (sr.value! (sr.get Node "tail") Env)))
  Kind Node Env -> (st.value-kind! Kind Node Env))

(define sr.values!
  [] _ -> true
  [Node | More] Env -> (and (sr.value! Node Env) (sr.values! More Env)))

\\ Patterns bind new source identifiers. Repeated names are rejected rather
\\ than accidentally converting an equality constraint into rebinding.
(define sr.pattern-binders
  Node Env -> (sr.pattern-kind (sr.get Node "kind") Node Env))

(define sr.pattern-kind
  "var" Node _ -> [(sr.binder Node)]
  "integer" Node _ -> (do (sr.value! Node []) [])
  "atom" Node _ -> (do (sr.value! Node []) [])
  "nil" Node _ -> (do (sr.value! Node []) [])
  "cons" Node Env ->
    (let Fields (sr.fields! Node ["kind" "head" "tail" "pooled" "span"])
      (append (sr.pattern-binders (sr.get Node "head") Env)
              (sr.pattern-binders (sr.get Node "tail") Env)))
  Kind Node Env -> (st.pattern-kind Kind Node Env))

(define sr.patterns-binders
  [] _ -> []
  [Node | More] Env -> (append (sr.pattern-binders Node Env) (sr.patterns-binders More Env)))

(define sr.def-key
  Module Definition ->
    [Module (sr.get Definition "name") (length (sr.array (sr.get Definition "params")))])

(define sr.defs-in
  _ [] -> []
  Module [Node | More] ->
    (if (= (sr.get Node "kind") "def")
        [[(sr.def-key Module Node) Node] | (sr.defs-in Module More)]
        (if (= (sr.get Node "kind") "mutual")
            (append (sr.defs-in Module (sr.array (sr.get Node "defs")))
                    (sr.defs-in Module More))
            (sr.defs-in Module More))))

(define sr.defs
  [] -> []
  [File | More] ->
    (append (sr.defs-in (sr.get File "module") (sr.array (sr.get File "contents")))
            (sr.defs More)))

(define sr.def-keys
  [] -> []
  [[Key _] | More] -> [Key | (sr.def-keys More)])

(define sr.find-def
  Key [[Key Definition] | _] -> Definition
  Key [_ | More] -> (sr.find-def Key More)
  _ [] -> missing)

(define sr.lookup-def
  Files Module Name Arity ->
    (sr.required (sr.find-def [Module Name Arity] (sr.defs Files))))

(define sr.has-def?
  Files Module Name Arity ->
    (not (= (sr.find-def [Module Name Arity] (sr.defs Files)) missing)))

(define ss.primitive?
  "Erlang.erlang" "self" 0 -> true
  "Erlang.erlang" "make_ref" 0 -> true
  "Erlang.erlang" "get" 0 -> true
  "Erlang.erlang" "get" 1 -> true
  "Erlang.erlang" "get_keys" 0 -> true
  "Erlang.erlang" "get_keys" 1 -> true
  "Erlang.erlang" "put" 2 -> true
  "Erlang.erlang" "erase" 0 -> true
  "Erlang.erlang" "erase" 1 -> true
  _ _ _ -> false)

(define ss.remote-purity!
  Node ->
    (let Module (sr.get Node "module")
         Name (sr.get Node "name")
         Arity (length (sr.array (sr.get Node "args")))
         Purity (sr.get Node "purity")
         Dispatches (sr.get-or Node "dispatches" jfalse)
         DispatchOK (sr.require (element? Dispatches [jtrue jfalse])
                                 "remote call dispatch marker must be boolean")
         Named (and (= Module "Erlang.erlang") (sr.named-dispatch? Name Arity))
         NamedOK (sr.require (or (not Named) (= Dispatches jtrue))
                              "explicit dynamic call requires a dispatch marker")
      (sr.require
        (if (ss.primitive? Module Name Arity) (= Purity "sequential")
          (or (= Purity "pure")
              (and (= Purity "sequential") (not (= Module "Erlang.erlang")))))
        "unsupported remote call purity or sequential primitive")))

(define sr.builtin?
  "is_integer" 1 -> true
  "is_bitstring" 1 -> true
  "is_binary" 1 -> true
  "bit_size" 1 -> true
  "byte_size" 1 -> true
  "+" 2 -> true
  "==" 2 -> true
  "=:=" 2 -> true
  Name Arity -> (or (sn.builtin? Name Arity)
                   (or (sb.builtin? Name Arity)
                       (st.builtin? "Erlang.erlang" Name Arity))))

(define sr.named-dispatch?
  "apply" 2 -> true
  "apply" 3 -> true
  "make_fun" 3 -> true
  _ _ -> false)

(define sr.runtime-builtin?
  "Erlang.erlang" Name Arity ->
    (or (sr.named-dispatch? Name Arity)
        (or (ss.primitive? "Erlang.erlang" Name Arity) (sr.builtin? Name Arity)))
  Module Name Arity -> (st.builtin? Module Name Arity))

(define sr.callee!
  _ "Erlang.erlang" Name Arity ->
    (sr.require (sr.runtime-builtin? "Erlang.erlang" Name Arity) "unsupported Erlang runtime primitive")
  Files Module Name Arity ->
    (sr.require (or (sr.runtime-builtin? Module Name Arity)
                    (sr.has-def? Files Module Name Arity))
                "missing source function or wrong arity"))

(define sr.comp!
  Node Env Files Module ->
    (let Kind (sr.get Node "kind") Width (sc.result-width! Kind Env)
      (sr.comp-kind! Kind Node Env Files Module)))

(define sr.comp-kind!
  "local_call" Node Env Files Module ->
    (let Fields (sr.fields! Node ["kind" "name" "args" "span"])
         Args (sr.array (sr.get Node "args"))
         Values (sr.values! Args Env)
      (sr.callee! Files Module (sr.get Node "name") (length Args)))
  "remote_call" Node Env Files _ ->
    (let Fields (sr.fields! Node ["kind" "module" "name" "args" "purity" "dispatches" "span"])
         Pure (ss.remote-purity! Node)
         Args (sr.array (sr.get Node "args"))
         Values (sr.values! Args Env)
      (sr.callee! Files (sr.get Node "module") (sr.get Node "name") (length Args)))
  "fun_call" Node Env Files Module ->
    (let Fields (sr.fields! Node ["kind" "function" "args" "span"])
         Function (sr.value! (sr.get Node "function") Env)
         Args (sr.array (sr.get Node "args"))
      (sr.values! Args Env))
  "match" Node Env Files Module ->
    (sc.comp-kind! "match" Node Env Files Module)
  "raise" Node Env _ _ ->
    (let Fields (sr.fields! Node ["kind" "class" "reason" "span"])
         Class (sr.require (element? (sr.get Node "class") ["error" "throw" "exit"])
                           "unsupported exception class")
      (sr.value! (sr.get Node "reason") Env))
  Kind Node Env Files Module -> (sc.comp-kind! Kind Node Env Files Module))

(define sr.cases!
  [] _ _ _ _ -> true
  [Case | More] Arity Env Files Module ->
    (let Fields (sr.fields! Case ["patterns" "body" "span"])
         Patterns (sr.array (sr.get Case "patterns"))
         ArityOK (sr.require (= (length Patterns) Arity) "case pattern arity mismatch")
         Binders (sr.patterns-binders Patterns Env)
         Unique (sr.require (sr.unique? Binders) "repeated pattern binder is unsupported")
         Body (sr.comp! (sr.get Case "body") (append Binders Env) Files Module)
      (sr.cases! More Arity Env Files Module)))

(define sr.content!
  "theorem" _ _ _ -> true
  "fun_table" Node Files Module -> (st.fun-table! Node Files Module)
  "mutual" Node Files Module -> (sc.mutual! Node Files Module)
  "def" Node Files Module ->
    (let Fields (sr.fields! Node ["kind" "name" "params" "body" "purity" "dispatches" "measure" "span"])
         NameOK (sr.require (sr.names? [(sr.get Node "name")]) "invalid definition name")
         Pure (sr.require (element? (sr.get Node "purity") ["pure" "sequential"])
                          "only pure and sequential definitions are supported")
         Dispatches (sr.get-or Node "dispatches" jfalse)
         DispatchesOK (sr.require (element? Dispatches [jtrue jfalse])
                                   "dispatches marker must be boolean")
         ModuleOK (sr.require (not (= Module "Erlang.erlang"))
                              "source definitions may not replace runtime primitives")
         Binders (sr.binders (sr.array (sr.get Node "params")))
         Measure (sr.measure! (sr.get-or Node "measure" missing) (length Binders))
         RuntimeOK (sr.require (not (sr.runtime-builtin? Module (sr.get Node "name") (length Binders)))
                               "source definitions may not replace runtime primitives")
         Unique (sr.require (sr.unique? Binders) "duplicate parameter")
      (sr.comp! (sr.get Node "body") Binders Files Module))
  _ _ _ _ -> (sr.fail "only ordinary def and theorem declarations are supported"))

\\ The frontend's measure is a Lean termination annotation. The Shen
\\ evaluator checks this field's shape and uses its own execution fuel.
(define sr.measure!
  missing _ -> true
  Json Arity ->
    (let Coordinates (sr.array Json)
         Nonempty (sr.require (not (= Coordinates [])) "measure must have at least one coordinate")
      (sr.measure-coordinates! Coordinates Arity)))

(define sr.measure-coordinates!
  [] _ -> true
  [Coordinate | More] Arity ->
    (and (sr.measure-coordinate! Coordinate (sr.get-or Coordinate "const" missing) Arity)
         (sr.measure-coordinates! More Arity)))

(define sr.measure-coordinate!
  Coordinate missing Arity ->
    (let Fields (sr.fields! Coordinate ["param" "offset"])
         Index (sr.integer (sr.get Coordinate "param"))
         Offset (sr.integer (sr.get Coordinate "offset"))
      (sr.require (and (and (sr.digits? Index) (sr.digits? Offset))
                       (= (sn.compare-int Index (str Arity)) lt))
                  "measure parameter index or offset is out of range"))
  Coordinate Const _ ->
    (let Fields (sr.fields! Coordinate ["const"])
      (sr.require (sr.digits? (sr.integer Const)) "measure constant must be nonnegative")))

(define sr.contents!
  [] _ _ -> true
  [Node | More] Files Module ->
    (and (sr.content! (sr.get Node "kind") Node Files Module)
         (sr.contents! More Files Module)))

\\ Lean may share a named literal across a file. An inline occurrence may
\\ be used by Shen only once each occurrence has the same closed value.
(define sr.literal-pools!
  [jo Entries] Pool ->
    (let Name (sr.entry "pooled" Entries missing)
         Next (sr.literal-pool! Name [jo Entries] Pool)
      (sr.literal-pool-fields! Entries Next))
  [ja Items] Pool -> (sr.literal-pool-items! Items Pool)
  _ Pool -> Pool)

(define sr.literal-pool-fields!
  [] Pool -> Pool
  [[_ Value] | More] Pool ->
    (sr.literal-pool-fields! More (sr.literal-pools! Value Pool)))

(define sr.literal-pool-items!
  [] Pool -> Pool
  [Item | More] Pool ->
    (sr.literal-pool-items! More (sr.literal-pools! Item Pool)))

(define sr.literal-pool!
  missing _ Pool -> Pool
  Name Node Pool ->
    (let NameOK (sr.require (sr.names? [Name]) "invalid pooled literal name")
         KindOK (sr.require (element? (sr.get Node "kind") ["tuple" "map" "cons" "bitstring"])
                            "unsupported pooled literal kind")
         Ground (sc.value! Node [])
         Value (sr.eval-value Node [])
         Prior (sr.entry Name Pool missing)
      (if (= Prior missing) [[Name Value] | Pool]
        (let Same (sr.require (= Value Prior) "conflicting pooled literal contents")
          Pool))))

(define sr.file!
  File Files ->
    (let Fields (sr.fields! File ["file" "module" "imports" "contents" "dispatcher_purity"])
         Module (sr.get File "module")
         ModuleOK (sr.require (sr.names? [Module]) "invalid module name")
         PathOK (sr.require (string? (sr.get File "file")) "invalid source file metadata")
         DispatcherPurity (sr.get-or File "dispatcher_purity" "pure")
         DispatcherOK (sr.require (element? DispatcherPurity ["pure" "apply" "sequential"])
                                  "unsupported function dispatcher purity")
         Imports (sr.array (sr.get File "imports"))
         ImportsOK (sr.require (and (sr.names? Imports) (sr.unique? Imports)) "invalid imports")
         Contents (sr.get File "contents")
         Pool (sr.literal-pools! Contents [])
      (sr.contents! (sr.array Contents) Files Module)))

(define sr.files!
  [] _ -> true
  [File | More] Files -> (and (sr.file! File Files) (sr.files! More Files)))

(define sr.module-names
  [] -> []
  [File | More] -> [(sr.get File "module") | (sr.module-names More)])

(define sr.validate
  Request ->
    (let JSON (sr.json! Request)
         Fields (sr.fields! Request ["version" "files" "command" "options" "debug_dir"])
         Command (sr.require (= (sr.get-or Request "command" "verify") "verify")
                             "unsupported Lynx backend command")
         Options (sr.require (= (sr.get-or Request "options" [jo []]) [jo []])
                             "Shen backend options are not implemented")
         Debug (sr.require (string? (sr.get-or Request "debug_dir" ""))
                           "debug_dir must be a string")
         Version (sr.require (= (sr.get Request "version") "1.0") "unsupported leanJ version")
         Files (sr.files Request)
         Modules (sr.require (sr.unique? (sr.module-names Files)) "duplicate module")
         Definitions (sr.require (sr.unique? (sr.def-keys (sr.defs Files))) "duplicate function")
         FunctionEntries (sr.require (sr.unique? (st.fun-keys Files))
                                      "duplicate function table entry")
         FunctionTables (sr.require (<= (st.fun-table-count Files) 1)
                                      "only Erlang.program.fun_table is supported")
      (sr.files! Files Files)))

\\ Symbolic values have no imposed source types. Case refinements only say
\\ whether one original arbitrary Term is an integer; noninteger is broad.
(define sr.refinement
  Name [[Name Refinement] | _] -> Refinement
  Name [_ | More] -> (sr.refinement Name More)
  _ [] -> unknown)

(define sr.integer-status
  [ev-int _] _ -> yes
  [ev-add _ _] _ -> yes
  [ev-var [bitstring-measure _ _]] _ -> yes
  [ev-var [integer-negation _]] _ -> yes
  [ev-var [integer-product _ _]] _ -> yes
  [ev-var [integer-tdiv _ _]] _ -> yes
  [ev-var [integer-trem _ _]] _ -> yes
  [ev-var [integer-bsr _ _]] _ -> yes
  [ev-var [integer-band15 _]] _ -> yes
  [ev-var Name] Context ->
    (sr.refinement-status (sr.refinement Name Context))
  [ev-float _ _ _] _ -> no
  [ev-float-neg _] _ -> no
  [ev-atom _] _ -> no
  [ev-nil] _ -> no
  [ev-cons _ _] _ -> no
  [ev-tuple _] _ -> no
  [ev-map _] _ -> no
  [ev-bitstring _ _] _ -> no
  [ev-function _ _ _ _ _] _ -> no
  [ev-pid _] _ -> no
  [ev-reference _] _ -> no
  _ _ -> unknown)

(define sr.refinement-status
  integer -> yes
  negative-integer -> yes
  nonnegative-integer -> yes
  noninteger -> no
  float -> no
  binary -> no
  unaligned-bitstring -> no
  _ -> unknown)

(define sr.float-status
  [ev-float _ _ _] _ -> yes
  [ev-float-neg _] _ -> yes
  [ev-var [bitstring-measure _ _]] _ -> no
  [ev-var [integer-negation _]] _ -> no
  [ev-var [integer-product _ _]] _ -> no
  [ev-var [integer-tdiv _ _]] _ -> no
  [ev-var [integer-trem _ _]] _ -> no
  [ev-var [integer-bsr _ _]] _ -> no
  [ev-var [integer-band15 _]] _ -> no
  [ev-var Name] Context -> (sr.refined-float-status (sr.refinement Name Context))
  Value _ -> (if (= (sr.shape Value) unknown) unknown no))

(define sr.refined-float-status
  float -> yes
  nonfloat -> no
  integer -> no
  negative-integer -> no
  nonnegative-integer -> no
  binary -> no
  unaligned-bitstring -> no
  _ -> unknown)

(define sr.nonnumeric?
  [ev-atom _] -> true
  [ev-nil] -> true
  [ev-cons _ _] -> true
  [ev-tuple _] -> true
  [ev-map _] -> true
  [ev-function _ _ _ _ _] -> true
  [ev-pid _] -> true
  [ev-reference _] -> true
  [ev-bitstring _ _] -> true
  _ -> false)

\\ Associativity and additive zero apply only AFTER both operands have
\\ been established as integers. No machine-number arithmetic is used.
(define sr.add-normal
  Left Right -> (sn.add-normal Left Right))

(define sr.add
  Left Right Context -> [error "error" [ev-atom "badarith"]]
    where (or (sr.nonnumeric-in-context? Left Context) (sr.nonnumeric-in-context? Right Context))
  [ev-float Sign Exp Fraction] Right _ ->
    (sn.float-arithmetic "+" [ev-float Sign Exp Fraction] Right)
  Left [ev-float Sign Exp Fraction] _ ->
    (sn.float-arithmetic "+" Left [ev-float Sign Exp Fraction])
  Left Right Context ->
    (if (and (= (sr.integer-status Left Context) yes)
             (= (sr.integer-status Right Context) yes))
       (sn.add-integers Left Right Context)
      [blocked "addition requires a known numeric case"]))

(define sr.truth-result
  yes -> [ok [ev-atom "true"]]
  no -> [ok [ev-atom "false"]]
  _ -> [blocked "symbolic predicate is undecided"])

(define sr.and-status
  no _ -> no
  _ no -> no
  yes yes -> yes
  _ _ -> unknown)

(define sr.atom-excluded?
  Name Atom [[atom-excluded Name Atom] | _] -> true
  Name Atom [_ | More] -> (sr.atom-excluded? Name Atom More)
  _ _ [] -> false)

\\ Equality is reflexive over arbitrary Erlang terms. Different symbolic
\\ expressions are NOT evidence of inequality. Loose numeric equality may
\\ equate an integer and a float, even in the noninteger case of a split.
(define sr.equal
  X X _ _ -> yes
  [ev-pid _] [ev-pid _] _ _ -> no
  [ev-reference _] [ev-reference _] _ _ -> no
  [ev-int A] [ev-int B] _ _ -> (if (= A B) yes no)
  Value [ev-int Number] Context _ ->
    (sr.bounded-integer-equality Value Number Context)
    where (= (sr.integer-status Value Context) yes)
  [ev-int Number] Value Context _ ->
    (sr.bounded-integer-equality Value Number Context)
    where (= (sr.integer-status Value Context) yes)
  [ev-float _ "0" "0"] [ev-float _ "0" "0"] _ false -> yes
  [ev-float _ _ _] [ev-float _ _ _] _ _ -> no
  [ev-int Integer] [ev-float Sign Exponent Fraction] _ false ->
    (sn.equal-integer-float Integer Sign Exponent Fraction)
  [ev-float Sign Exponent Fraction] [ev-int Integer] _ false ->
    (sn.equal-integer-float Integer Sign Exponent Fraction)
  [ev-atom A] [ev-atom B] _ _ -> (if (= A B) yes no)
  [ev-var Name] [ev-atom Atom] Context _ -> no
    where (sr.atom-excluded? Name Atom Context)
  [ev-atom Atom] [ev-var Name] Context _ -> no
    where (sr.atom-excluded? Name Atom Context)
  Left Right Context _ -> yes
    where (and (= (sr.integer-status Left Context) yes)
      (and (= (sr.integer-status Right Context) yes)
           (= (sn.equality-view Left Context) (sn.equality-view Right Context))))
  Left Right Context _ -> yes
    where (and (sn.exact-integer? Left Context)
      (and (sn.exact-integer? Right Context)
        (or (sn.same-linear-value? Left Right)
          (or (sn.same-stride-offset? Left Right) (sn.same-stride-offset? Right Left)))))
  Left Right Context _ -> yes
    where (and (= (sr.integer-status Left Context) yes)
      (and (= (sr.integer-status Right Context) yes)
        (or (and (= (sn.integer-expression-relation Left Right Context) at-least)
                 (= (sn.integer-expression-relation Right Left Context) at-least))
            (and (sn.exact-integer? Left Context)
              (and (sn.exact-integer? Right Context)
                (and (= (sn.linear-order Left Right Context) at-least)
                     (= (sn.linear-order Right Left Context) at-least)))))))
  Left Right Context _ -> no
    where (and (= (sr.integer-status Left Context) yes)
      (and (= (sr.integer-status Right Context) yes)
        (or (= (sn.integer-expression-relation Left Right Context) below)
            (= (sn.integer-expression-relation Right Left Context) below))))
  [ev-var Left] [ev-var Right] Context _ ->
    (if (= (sn.integer-relation Left Right Context) equal) yes no)
    where (and (= (sr.integer-status [ev-var Left] Context) yes)
      (and (= (sr.integer-status [ev-var Right] Context) yes)
        (element? (sn.integer-relation Left Right Context) [below equal above])))
  [ev-var [integer-product A B]] [ev-var [integer-product C D]] Context _ ->
    (if (or (and (= (sr.equal A C Context true) yes) (= (sr.equal B D Context true) yes))
            (and (= (sr.equal A D Context true) yes) (= (sr.equal B C Context true) yes)))
      yes unknown)
  [ev-bitstring A ABits] [ev-bitstring B BBits] _ _ ->
    (if (and (= ABits BBits) (= A B)) yes no)
  [ev-function AE AM AN AA AC] [ev-function BE BM BN BA BC] Context Exact ->
    \\ Function identity fields are exact; captures use the enclosing equality mode.
    (if (and (= AE BE) (and (= AM BM) (and (= AN BN) (= AA BA))))
      (st.equal-list AC BC Context Exact)
      no)
  [ev-cons AH AT] [ev-cons BH BT] Context Exact ->
    (sr.and-status (sr.equal AH BH Context Exact) (sr.equal AT BT Context Exact))
  [ev-tuple A] [ev-tuple B] Context Exact -> (st.equal [ev-tuple A] [ev-tuple B] Context Exact)
  [ev-map A] [ev-map B] Context Exact -> (st.equal [ev-map A] [ev-map B] Context Exact)
  Left Right Context Exact ->
    (if (sr.definitely-distinct? Left Right Context Exact) no unknown))

(define sr.bounded-integer-equality
  Value Number Context ->
    (let Lower (sn.integer-expression-cut Value Number Context)
         Upper (sn.integer-expression-cut Value (sn.add-signed Number "1") Context)
      (if (or (= Lower below) (= Upper at-least)) no
        (if (and (= Lower at-least) (= Upper below)) yes unknown))))

(define sr.shape
  [ev-var [byte-prefix _ _]] -> bitstring
  [ev-var [byte-suffix _ _]] -> bitstring
  [ev-var [radix-tuple-update _ _ _]] -> tuple
  [ev-float _ _ _] -> float
  [ev-float-neg _] -> float
  [ev-int _] -> integer
  [ev-add _ _] -> integer
  [ev-var [bitstring-measure _ _]] -> integer
  [ev-var [integer-negation _]] -> integer
  [ev-var [integer-product _ _]] -> integer
  [ev-var [integer-tdiv _ _]] -> integer
  [ev-var [integer-trem _ _]] -> integer
  [ev-var [integer-bsr _ _]] -> integer
  [ev-var [integer-band15 _]] -> integer
  [ev-atom _] -> atom
  [ev-nil] -> nil
  [ev-cons _ _] -> cons
  [ev-tuple _] -> tuple
  [ev-map _] -> map
  [ev-bitstring _ _] -> bitstring
  [ev-function _ _ _ _ _] -> function
  [ev-pid _] -> pid
  [ev-reference _] -> reference
  _ -> unknown)

(define sr.definitely-distinct?
  Left Right Context Exact ->
    (let L (sr.shape-in-context Left Context)
         R (sr.shape-in-context Right Context)
      (or (and (not (= L unknown))
               (and (not (= R unknown))
                    (and (not (= L R)) (or Exact (not (sr.mixed-number-shapes? L R))))))
        (or (element? (sn.refined-integer-order Left Right Context) [lt gt])
            (if Exact
              (or (and (= (sr.integer-status Left Context) yes)
                       (= (sr.integer-status Right Context) no))
                  (and (= (sr.integer-status Right Context) yes)
                       (= (sr.integer-status Left Context) no)))
              false)))))

(define sr.mixed-number-shapes?
  integer float -> true
  float integer -> true
  _ _ -> false)

\\ Recover concrete shape information without treating a negative
\\ refinement (such as noninteger) as a positive type.
(define sr.shape-in-context
  Value Context ->
    (let Shape (sr.shape Value)
      (if (= Shape unknown)
        (if (= (sr.integer-status Value Context) yes) integer
          (if (= (sr.float-status Value Context) yes) float
            (if (= (sr.bitstring-status Value Context false) yes) bitstring unknown)))
        Shape)))

(define sr.nonnumeric-in-context?
  Value Context -> (not (element? (sr.shape-in-context Value Context) [unknown integer float])))

(define sr.builtin
  "is_integer" [Value] Context -> (sr.truth-result (sr.integer-status Value Context))
  "is_bitstring" [Value] Context -> (sr.truth-result (sr.bitstring-status Value Context false))
  "is_binary" [Value] Context -> (sr.truth-result (sr.bitstring-status Value Context true))
  "bit_size" [[ev-bitstring Bytes LastBits]] _ ->
    [ok [ev-int (st.bitstring-size Bytes LastBits)]]
  "byte_size" [[ev-bitstring Bytes _]] _ ->
    [ok [ev-int (sn.small-decimal (length Bytes))]]
  Name [[ev-var [byte-prefix Bytes Tail]]] Context ->
    (sr.prefixed-size Name Tail Context (length Bytes))
    where (element? Name ["bit_size" "byte_size"])
  Name [[ev-var [byte-suffix Head Bytes]]] Context ->
    (sr.prefixed-size Name Head Context (length Bytes))
    where (element? Name ["bit_size" "byte_size"])
  Name [[ev-var [utf8-prefix [ev-int Scalar] Tail]]] Context ->
    (sr.utf8-prefixed-size Name Tail Context (length (st.utf8-bytes (sn.small-from-mag Scalar))))
    where (element? Name ["bit_size" "byte_size"])
  Name [[ev-var [utf8-prefix [ev-var Scalar] Tail]]] Context ->
    (sr.utf8-prefixed-size Name Tail Context
      (sr.utf8-width (sn.known-integer-cut Scalar "128" Context)
                     (sn.known-integer-cut Scalar "2048" Context)
                     (sn.known-integer-cut Scalar "65536" Context)))
    where (element? Name ["bit_size" "byte_size"])
  \\ The key records the exact measurement of the same refined value.
  Name [[ev-var Var]] Context ->
    (if (= (sr.bitstring-status [ev-var Var] Context false) yes)
      [ok [ev-var [bitstring-measure Name Var]]]
      (sr.bitstring-arg-error Name [ev-var Var] Context))
    where (element? Name ["bit_size" "byte_size"])
  "bit_size" [Value] Context -> (sr.bitstring-arg-error "bit_size" Value Context)
  "byte_size" [Value] Context -> (sr.bitstring-arg-error "byte_size" Value Context)
  "+" [Left Right] Context -> (sr.add Left Right Context)
  "==" [Left Right] Context -> (sr.order-equal Left Right Context)
  "=:=" [Left Right] Context -> (sr.truth-result (sr.equal Left Right Context true))
  Name Args Context ->
    (if (sn.builtin? Name (length Args)) (sn.builtin Name Args Context)
      (if (sb.builtin? Name (length Args)) (sb.builtin Name Args Context)
        (st.builtin "Erlang.erlang" Name Args Context))))

(define sr.utf8-width
  below _ _ -> 1
  at-least below _ -> 2
  _ at-least below -> 3
  _ _ at-least -> 4
  _ _ _ -> unknown)

(define sr.utf8-prefixed-size
  _ _ _ unknown -> [blocked "UTF-8 prefix width is undecided"]
  Name Tail Context Bytes -> (sr.prefixed-size Name Tail Context Bytes))

(define sr.prefixed-size
  Name Tail Context Bytes ->
    (let Scale (if (= Name "bit_size") 8 1)
      (sr.size-plus (sr.builtin Name [Tail] Context) (sn.small-decimal (* Bytes Scale)))))

(define sr.size-plus
  [ok Width] Offset -> [ok (sr.add-normal Width [ev-int Offset])]
  Result _ -> Result)

(define sr.bitstring-status
  [ev-var [byte-prefix _ _]] _ _ -> yes
  [ev-var [byte-suffix _ _]] _ _ -> yes
  [ev-var [utf8-prefix _ _]] _ _ -> yes
  [ev-var [bitstring-measure _ _]] _ _ -> no
  [ev-var [integer-negation _]] _ _ -> no
  [ev-var [integer-product _ _]] _ _ -> no
  [ev-var [integer-bsr _ _]] _ _ -> no
  [ev-var [integer-band15 _]] _ _ -> no
  [ev-bitstring _ LastBits] _ true -> (if (= LastBits "0") yes no)
  [ev-bitstring _ _] _ false -> yes
  [ev-var Name] Context Aligned -> (sr.refined-bitstring-status (sr.refinement Name Context) Aligned)
  Value _ _ ->
    (if (= (sr.shape Value) unknown) unknown no))
(define sr.refined-bitstring-status
  binary _ -> yes
  nonbinary true -> no
  unaligned-bitstring true -> no
  unaligned-bitstring false -> yes
  nonbitstring _ -> no
  Refinement _ -> (if (or (= (sr.refinement-status Refinement) yes)
                          (= (sr.refined-float-status Refinement) yes)) no unknown))
(define sr.bitstring-arg-error
  Name Value _ ->
    (if (= (sr.shape Value) unknown)
      [blocked (cn Name " requires a known bitstring case")]
      [error "error" [ev-atom "badarg"]]))

(define sr.environment
  [] [] -> []
  [Param | Params] [Value | Values] ->
    [[(sr.binder Param) Value] | (sr.environment Params Values)]
  _ _ -> (sr.fail "source call arity mismatch"))

(define sr.env-value
  Id [[Id Value] | _] -> Value
  Id [_ | More] -> (sr.env-value Id More)
  _ [] -> (sr.fail "unbound source variable during evaluation"))

(define sr.eval-value
  Node Env -> (sr.eval-value-kind (sr.get Node "kind") Node Env))

(define sr.eval-value-kind
  "var" Node Env -> (sr.env-value (sr.binder Node) Env)
  "integer" Node _ -> [ev-int (sr.integer (sr.get Node "value"))]
  "atom" Node _ -> [ev-atom (sr.get Node "value")]
  "nil" _ _ -> [ev-nil]
  "cons" Node Env ->
    [ev-cons (sr.eval-value (sr.get Node "head") Env)
             (sr.eval-value (sr.get Node "tail") Env)]
  Kind Node Env -> (st.eval-value-kind Kind Node Env))

(define sr.eval-values
  [] _ -> []
  [Node | More] Env -> [(sr.eval-value Node Env) | (sr.eval-values More Env)])

\\ Facts are supplied only by trusted checker rules after they have established
\\ each exact successful return. They travel lexically with refinements, never
\\ from certificate data. A fact may replace a source-defined call or a
\\ nested append, and only on identical resolved module, name and arguments.
(define sr.return-fact
  Module Name Args [[returns Module Name Args Value] | _] -> [found Value]
  Module Name Args [_ | More] -> (sr.return-fact Module Name Args More)
  _ _ _ [] -> missing)

(define sr.scoped-fact
  Module Name Args [[scoped-return-facts Facts] | _] ->
    (sr.return-fact Module Name Args Facts)
  Module Name Args [_ | More] -> (sr.scoped-fact Module Name Args More)
  _ _ _ [] -> missing)

(define sr.scoped-facts
  [[scoped-return-facts Facts] | _] -> Facts
  [_ | More] -> (sr.scoped-facts More)
  [] -> [])

\\ Decisions come only from checked =< facts closed under transitivity and swap.
\\ >=, > and < are the same total order; an unknown decision stays unknown.
(define sr.order-fact-value
  "=<" Left Right Facts -> (sn.le-decision Left Right Facts)
  ">=" Left Right Facts -> (sn.le-decision Right Left Facts)
  ">" Left Right Facts -> (sn.flip-decision (sn.le-decision Left Right Facts))
  "<" Left Right Facts -> (sn.flip-decision (sn.le-decision Right Left Facts))
  _ _ _ _ -> unknown)

\\ Erlang == is the equivalence induced by term order. A checked false =<
\\ in either direction is strict, so the terms are not equivalent. Both
\\ directions checked true means they are equivalent. One direction, or an
\\ undecided comparison, does not decide ==.
(define sr.order-equal
  Left Right Context ->
    (let Facts (sr.scoped-facts Context)
         Forward (sn.le-decision Left Right Facts)
         Backward (sn.le-decision Right Left Facts)
      (if (or (= Forward false) (= Backward false)) [ok [ev-atom "false"]]
        (if (and (= Forward true) (= Backward true)) [ok [ev-atom "true"]]
          (sr.truth-result (sr.equal Left Right Context false))))))

(define sr.eval-call-with-facts
  Files Module Name Args Context Fuel Facts ->
    (sr.eval-call-original Files Module Name Args
      [[scoped-return-facts Facts] | Context] Fuel))

(define sr.eval-call
  Files Module Name Args Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sr.eval-call-fact (sr.scoped-fact Module Name Args Context)
        Files Module Name Args Context Fuel)))

(define sr.eval-call-fact
  [found Value] _ "Erlang.erlang" "++" [_ _] _ _ -> [ok Value]
  \\ A checked cases-erlang-order proof supplies the result of this total BIF.
  [found Value] _ "Erlang.erlang" "=<" [_ _] _ _ -> [ok Value]
  \\ Both outcomes are checked by cases-erlang-inequality.
  [found Value] _ "Erlang.erlang" "/=" [_ _] _ _ -> [ok Value]
  [found Value] _ "Erlang.erlang" "=:=" [_ _] _ _ -> [ok Value]
  \\ These exact integer-operation returns were already proved in the
  \\ lexically scoped return judgment; no certificate can supply them as
  \\ assumptions. Preserve their actual results rather than re-evaluating
  \\ symbolic operands.
  [found Value] _ "Erlang.erlang" "bsr" [_ _] _ _ -> [ok Value]
  [found Value] _ "Erlang.erlang" "band" [_ _] _ _ -> [ok Value]
  missing Files "Erlang.erlang" Name [Left Right] Context Fuel ->
    (let Decision (sr.order-fact-value Name Left Right (sr.scoped-facts Context))
      (if (= Decision unknown)
        (sr.eval-call-original Files "Erlang.erlang" Name [Left Right] Context Fuel)
        [ok [ev-atom (if (= Decision true) "true" "false")]]))
    where (element? Name ["=<" ">=" ">" "<"])
  [found Value] Files Module Name Args Context Fuel ->
    (if (and (not (sr.runtime-builtin? Module Name (length Args)))
             (sr.has-def? Files Module Name (length Args)))
      [ok Value]
      (sr.eval-call-original Files Module Name Args Context Fuel))
  _ Files Module Name Args Context Fuel ->
    (sr.eval-call-original Files Module Name Args Context Fuel))

(define sr.eval-call-original
  Files Module Name Args Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (if (= Module "Erlang.erlang")
        (if (sr.named-dispatch? Name (length Args))
          (sr.named-dispatch Files Name Args Context Fuel)
          (sr.builtin Name Args Context))
        (if (and (= Module "Erlang.maps")
                 (and (= Name "fold") (= (length Args) 3)))
          (sr.map-fold Files (hd Args) (hd (tl Args)) (hd (tl (tl Args))) Context Fuel)
        (if (and (= Module "Erlang.maps")
                 (and (= Name "filter") (= (length Args) 2)))
          (sr.map-filter Files (hd Args) (hd (tl Args)) Context Fuel)
        (if (and (= Module "Erlang.maps")
                 (and (= Name "intersect_with") (= (length Args) 3)))
          (sr.map-intersect-with Files (hd Args) (hd (tl Args)) (hd (tl (tl Args))) Context Fuel)
        (if (and (= Module "Erlang.maps")
                 (and (= Name "merge_with") (= (length Args) 3)))
          (sr.map-merge-with Files (hd Args) (hd (tl Args)) (hd (tl (tl Args))) Context Fuel)
        (if (st.builtin? Module Name (length Args)) (st.builtin Module Name Args Context)
        (let Definition (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Definition "params")) Args)
          (sr.eval (sr.get Definition "body") Env Files Module Context (- Fuel 1)))))))))))

(define sr.eval
  Node Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sr.eval-kind (sr.get Node "kind") Node Env Files Module Context (- Fuel 1))))

(define sr.eval-kind
  "return" Node Env _ _ _ _ ->
    (sc.eval-return (sr.eval-values (sr.array (sr.get Node "values")) Env))
  "local_call" Node Env Files Module Context Fuel ->
    (sr.eval-call Files Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) Context Fuel)
  "remote_call" Node Env Files _ Context Fuel ->
    (sr.eval-call Files (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) Context Fuel)
  "fun_call" Node Env Files _ Context Fuel ->
    (sr.dynamic-call Files (sr.eval-value (sr.get Node "function") Env)
      (sr.eval-values (sr.array (sr.get Node "args")) Env) Context Fuel)
  "bind" Node Env Files Module Context Fuel ->
    (sr.after-bind (sr.eval (sr.get Node "computation") Env Files Module Context Fuel)
      (sr.array (sr.get Node "vars")) (sr.get Node "body")
      Env Files Module Context Fuel)
  "match" Node Env Files Module Context Fuel ->
    (sc.eval-kind "match" Node Env Files Module Context Fuel)
  "raise" Node Env _ _ _ _ ->
    [error (sr.get Node "class") (sr.eval-value (sr.get Node "reason") Env)]
  Kind Node Env Files Module Context Fuel -> (sc.eval-kind Kind Node Env Files Module Context Fuel))

(define sr.term-list
  [] -> [ev-nil]
  [Value | More] -> [ev-cons Value (sr.term-list More)])

(define sr.badfun
  Function -> [error "error" [ev-tuple [[ev-atom "badfun"] Function]]])

(define sr.badarity
  Function Args ->
    [error "error" [ev-tuple [[ev-atom "badarity"]
      [ev-tuple [Function (sr.term-list Args)]]]]])

(define sr.named-dispatch
  Files Name Args Context Fuel ->
    (if (sr.apply-dispatch? Context)
      (sr.named-dispatch-args Files Name Args Context Fuel)
      [blocked "explicit dynamic calls require a checked dispatcher"]))

(define sr.named-dispatch-args
  Files "apply" [Function Arguments] Context Fuel ->
    (sr.apply-arguments Files Function (sr.collect-arguments Arguments Context []) Context Fuel)
  Files "apply" [[ev-atom Module] [ev-atom Name] Arguments] Context Fuel ->
    (sr.apply-named-arguments Files Module Name (sr.collect-arguments Arguments Context []) Context Fuel)
  _ "apply" [Module Name _] Context _ ->
    (sr.named-target-error Module Name Context)
  Files "make_fun" [[ev-atom Module] [ev-atom Name] [ev-int Arity]] _ _ ->
    (if (= (sn.sign Arity) "-") [error "error" [ev-atom "badarg"]]
      (sr.named-function Files Module Name Arity))
  _ "make_fun" [[ev-atom _] [ev-atom _] Arity] Context _ ->
    (if (= (sr.integer-status Arity Context) no) [error "error" [ev-atom "badarg"]]
      [blocked "symbolic function arity is undecided"])
  _ "make_fun" [Module Name _] Context _ ->
    (sr.named-target-error Module Name Context))

(define sr.named-target-error
  Module Name Context ->
    (if (and (sr.atom-possible? Module Context) (sr.atom-possible? Name Context))
      [blocked "symbolic function identity is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define sr.atom-possible?
  [ev-atom _] _ -> true
  Value Context -> (st.undecided-shape? Value Context))

(define sr.collect-arguments
  [ev-nil] _ Acc -> [arguments (sn.rev Acc [])]
  [ev-cons Head Tail] Context Acc -> (sr.collect-arguments Tail Context [Head | Acc])
  Value Context _ ->
    (if (st.undecided-shape? Value Context) [blocked "symbolic argument list is undecided"]
      [error "error" [ev-atom "badarg"]]))

(define sr.apply-arguments
  Files Function [arguments Args] Context Fuel -> (sr.dynamic-call Files Function Args Context Fuel)
  _ _ Result _ _ -> Result)

(define sr.apply-named-arguments
  Files Module Name [arguments Args] Context Fuel ->
    (sr.apply-named-function Files (sr.named-function Files Module Name (sn.small-decimal (length Args)))
      Args Context Fuel)
  _ _ _ Result _ _ -> Result)

(define sr.apply-named-function
  Files [ok Function] Args Context Fuel -> (sr.dynamic-call Files Function Args Context Fuel)
  _ Result _ _ _ -> Result)

(define sr.named-function
  Files Module Name Arity ->
    (let Entry (st.find-fun-entry Module Name Arity Files)
      (if (= Entry missing) [blocked "function is absent from the program table"]
        (if (= (sr.array (sr.get Entry "captures")) [])
          [ok [ev-function jtrue Module Name Arity []]]
          [blocked "named function table entry has captures"]))))

(define sr.dynamic-call
  Files [ev-function External Module Name Arity Captures] Args Context Fuel ->
    (if (not (element? External [jtrue jfalse]))
      [blocked "malformed function value"]
      (if (not (and (not (= Arity ""))
                    (and (sr.digits? Arity) (= Arity (sr.strip-zeroes Arity)))))
        [blocked "malformed function arity"]
      (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (if (= Arity (st.count-decimal (length Args) "0"))
        (sr.dynamic-dispatch Files
          [ev-function External Module Name Arity Captures] Module Name Arity Captures Args
          Context Fuel)
        (sr.badarity [ev-function External Module Name Arity Captures] Args)))))
  Files [ev-var Name] _ Context _ ->
    [blocked "symbolic function application is undecided"]
  _ [ev-int Value] _ _ _ -> (sr.badfun [ev-int Value])
  _ [ev-add Left Right] _ _ _ -> (sr.badfun [ev-add Left Right])
  _ [ev-atom Name] _ _ _ -> (sr.badfun [ev-atom Name])
  _ [ev-nil] _ _ _ -> (sr.badfun [ev-nil])
  _ [ev-cons Head Tail] _ _ _ -> (sr.badfun [ev-cons Head Tail])
  _ [ev-tuple Values] _ _ _ -> (sr.badfun [ev-tuple Values])
  _ [ev-map Pairs] _ _ _ -> (sr.badfun [ev-map Pairs])
  _ Function _ _ _ -> [blocked "symbolic function application is undecided"])

(define sr.dynamic-dispatch
  Files Function Module Name Arity Captures Args Context Fuel ->
    (let Entry (st.find-fun-entry Module Name Arity Files)
      (if (= Entry missing)
        (sr.badfun Function)
        (if (sr.apply-dispatch? Context)
          (let ApplySafe (st.apply-fun-entry! Entry Files Context)
            (sr.dynamic-entry Entry Function Captures Args Files Context (- Fuel 1)))
          (sr.dynamic-entry Entry Function Captures Args Files Context (- Fuel 1))))))

(define sr.dynamic-entry
  missing Function _ _ _ _ _ -> (sr.badfun Function)
  Entry Function Captures Args Files Context Fuel ->
    (let CaptureParams (sr.binders (sr.array (sr.get Entry "captures")))
         CaptureOK (= (length CaptureParams) (length Captures))
      (if CaptureOK
        (let Env (append (sr.environment (sr.array (sr.get Entry "captures")) Captures)
                         (sr.environment (sr.array (sr.get Entry "args")) Args))
          (sr.eval (sr.get Entry "body") Env Files
            (st.source-module (sr.get Entry "module")) Context Fuel))
        [blocked "function capture count does not match table entry"])))

\\ Keep `maps:fold/3` within the checked pure function table. Map iteration
\\ order is explored by the all-map-orders checker; other iterator encodings
\\ whose Lean and OTP meanings differ remain blocked.
(define sr.map-fold
  Files Function Init Input Context Fuel ->
    (if (= (sr.function-arity Function) "3")
      (sr.map-fold-input Files Function Init Input Context Fuel)
      (if (st.undecided-shape? Function Context)
        [blocked "symbolic maps:fold function is undecided"]
        [error "error" [ev-atom "badarg"]])))
(define sr.function-arity
  [ev-function _ _ _ Arity _] -> Arity
  _ -> missing)
(define sr.map-fold-input
  Files Function Init [ev-map Pairs] Context Fuel ->
    (sr.map-fold-map Files Function Init Pairs (st.visible Pairs) Context Fuel)
  _ _ Init [ev-atom "none"] _ _ -> [ok Init]
  _ _ _ [ev-tuple [_ _ _]] _ _ ->
    [blocked "maps:fold tuple iterator differs between Lean and OTP"]
  Files _ _ Input Context _ ->
    (if (st.undecided-shape? Input Context)
      [blocked "symbolic maps:fold input is undecided"]
      (let PairList (sr.map-pair-list-status Input)
        (if (= PairList valid)
          [blocked "maps:fold pair-list input differs between Lean and OTP"]
          (if (= PairList unknown) [blocked "symbolic maps:fold iterator is undecided"]
            [error "error" [ev-tuple [[ev-atom "badmap"] Input]]])))))
(define sr.map-pair-list-status
  [ev-nil] -> valid
  [ev-cons [ev-tuple [_ _]] Tail] -> (sr.map-pair-list-tail (sr.map-pair-list-status Tail))
  [ev-cons [ev-var _] _] -> unknown
  [ev-cons _ _] -> invalid
  [ev-var _] -> unknown
  _ -> invalid)
(define sr.map-pair-list-tail
  valid -> valid
  unknown -> unknown
  invalid -> invalid)
(define sr.map-fold-map
  _ _ Init _ [visible []] _ _ -> [ok Init]
  Files Function Init Pairs [visible [[Key Value]]] Context Fuel ->
    (sr.map-fold-pairs Files Function [[Key Value]] Init Context Fuel)
  _ _ _ _ unknown _ _ -> [blocked "symbolic map key comparison is undecided"]
  Files Function Init Pairs [visible Visible] Context Fuel ->
    (let Key [map-fold-order Pairs]
         Selection (st.map-order-assignment Key Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Key Visible]
          [blocked "map fold order is unspecified"])
        (sr.map-fold-pairs Files Function Selection Init Context Fuel))))
(define sr.map-fold-pairs
  _ _ [] Acc _ _ -> [ok Acc]
  Files Function [[Key Value] | More] Acc Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sr.map-fold-after-callback
        (sr.map-fold-callback Files Function [Key Value Acc] Context (- Fuel 1))
        Files Function More Context (- Fuel 1))))
(define sr.map-fold-callback
  Files Function Args Context Fuel ->
    (sr.map-callback Files Function "3" Args Context Fuel))
(define sr.map-callback
  Files Function Arity Args Context Fuel ->
    (if (= (sr.function-external Function) jfalse)
      (let Module (sr.function-module Function)
           Name (sr.function-name Function)
           Entry (st.find-fun-entry Module Name Arity Files)
        (if (= Entry missing) [blocked "map callback is absent from the function table"]
          (let ApplySafe (st.apply-fun-entry! Entry Files Context)
            (sr.dynamic-call Files Function Args Context Fuel))))
      [blocked "external maps callbacks are unsupported"]))
(define sr.map-filter
  Files Predicate Input Context Fuel ->
    (if (= (sr.function-arity Predicate) "2")
      (sr.map-filter-input Files Predicate Input Context Fuel)
      (if (st.undecided-shape? Predicate Context)
        [blocked "symbolic maps:filter predicate is undecided"]
        [error "error" [ev-atom "badarg"]])))
(define sr.map-filter-input
  Files Predicate [ev-map Pairs] Context Fuel ->
    (sr.map-filter-map Files Predicate Pairs (st.visible Pairs) Context Fuel)
  _ _ [ev-atom "none"] _ _ -> [ok [ev-map []]]
  _ _ [ev-tuple [_ _ _]] _ _ ->
    [blocked "maps:filter tuple iterator differs between Lean and OTP"]
  _ Predicate Input Context _ ->
    (if (st.undecided-shape? Input Context)
      [blocked "symbolic maps:filter input is undecided"]
      (let PairList (sr.map-pair-list-status Input)
        (if (= PairList valid)
          [blocked "maps:filter pair-list input differs between Lean and OTP"]
          (if (= PairList unknown) [blocked "symbolic maps:filter iterator is undecided"]
            [error "error" [ev-tuple [[ev-atom "badmap"] Input]]])))))
(define sr.map-filter-map
  _ _ _ [visible []] _ _ -> [ok [ev-map []]]
  Files Predicate Pairs [visible [[Key Value]]] Context Fuel ->
    (sr.map-filter-pairs Files Predicate [[Key Value]] [] Context Fuel)
  _ _ _ unknown _ _ -> [blocked "symbolic map key comparison is undecided"]
  Files Predicate Pairs [visible Visible] Context Fuel ->
    (let Key [map-filter-order Pairs]
         Selection (st.map-order-assignment Key Context)
      (if (= Selection missing)
        (if (st.map-order-search? Context) [need-map-order Key Visible]
          [blocked "map filter order is unspecified"])
        (sr.map-filter-pairs Files Predicate Selection [] Context Fuel))))
(define sr.map-filter-pairs
  _ _ [] Kept _ _ -> [ok [ev-map (reverse Kept)]]
  Files Predicate [[Key Value] | More] Kept Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sr.map-filter-after-predicate
        (sr.map-callback Files Predicate "2" [Key Value] Context (- Fuel 1))
        Files Predicate [Key Value] More Kept Context (- Fuel 1))))
(define sr.map-filter-after-predicate
  [ok [ev-atom "true"]] Files Predicate Pair More Kept Context Fuel ->
    (sr.map-filter-pairs Files Predicate More [Pair | Kept] Context Fuel)
  [ok [ev-atom "false"]] Files Predicate _ More Kept Context Fuel ->
    (sr.map-filter-pairs Files Predicate More Kept Context Fuel)
  [ok Other] _ _ _ _ _ _ _ ->
    [error "error" [ev-tuple [[ev-atom "case_clause"] Other]]]
  Result _ _ _ _ _ _ _ -> Result)
(define sr.map-intersect-with
  Files Combiner Left Right Context Fuel ->
    (if (= (sr.function-arity Combiner) "3")
      (sr.map-intersect-input Files Combiner Left Right Context Fuel)
      (if (st.undecided-shape? Combiner Context)
        [blocked "symbolic maps:intersect_with combiner is undecided"]
        [error "error" [ev-atom "badarg"]])))
(define sr.map-intersect-input
  Files Combiner [ev-map Left] [ev-map Right] Context Fuel ->
    (sr.map-combine-prepare "intersect_with" Files Combiner Left Right []
      (st.map-combine-plan "intersect_with" (st.visible Left) Right Context) Context Fuel)
  Files _ [ev-map _] Right Context _ ->
    (if (st.undecided-shape? Right Context)
      [blocked "symbolic right map input is undecided"]
      [error "error" [ev-tuple [[ev-atom "badmap"] Right]]])
  Files _ Left _ Context _ ->
    (if (st.undecided-shape? Left Context)
      [blocked "symbolic left map input is undecided"]
      [error "error" [ev-tuple [[ev-atom "badmap"] Left]]]))
(define sr.map-merge-with
  Files Combiner Left Right Context Fuel ->
    (if (= (sr.function-arity Combiner) "3")
      (sr.map-merge-input Files Combiner Left Right Context Fuel)
      (if (st.undecided-shape? Combiner Context)
        [blocked "symbolic maps:merge_with combiner is undecided"]
        [error "error" [ev-atom "badarg"]])))
(define sr.map-merge-input
  Files Combiner [ev-map Left] [ev-map Right] Context Fuel ->
    (sr.map-combine-prepare "merge_with" Files Combiner Left Right Left
      (st.map-combine-plan "merge_with" (st.visible Right) Left Context) Context Fuel)
  Files _ [ev-map _] Right Context _ ->
    (if (st.undecided-shape? Right Context)
      [blocked "symbolic right map input is undecided"]
      [error "error" [ev-tuple [[ev-atom "badmap"] Right]]])
  Files _ Left _ Context _ ->
    (if (st.undecided-shape? Left Context)
      [blocked "symbolic left map input is undecided"]
      [error "error" [ev-tuple [[ev-atom "badmap"] Left]]]))
(define sr.map-combine-prepare
  _ _ _ _ _ _ unknown _ _ -> [blocked "symbolic map key comparison is undecided"]
  Operation Files Combiner Left Right Base [plan Calls Extra] Context Fuel ->
    (sr.map-combine-pairs Files Combiner (append Extra Base)
      (st.ordered-map-callbacks [map-combine-order Operation Left Right] [visible Calls] Context)
      [] Context Fuel))
(define sr.map-combine-pairs
  _ _ Base [ordered []] Acc _ _ -> [ok [ev-map (append (reverse Acc) Base)]]
  _ _ _ [ordered [_ | _]] _ _ Fuel -> [blocked "fuel-exhausted"] where (<= Fuel 0)
  Files Combiner Base [ordered [[Key Left Right] | More]] Acc Context Fuel ->
    (sr.map-combine-after (sr.map-callback Files Combiner "3" [Key Left Right] Context (- Fuel 1))
      Files Combiner Key Base More Acc Context (- Fuel 1))
  _ _ _ Failure _ _ _ -> Failure)
(define sr.map-combine-after
  [ok Value] Files Combiner Key Base More Acc Context Fuel ->
    (sr.map-combine-pairs Files Combiner Base [ordered More] [[Key Value] | Acc] Context Fuel)
  Failure _ _ _ _ _ _ _ _ -> Failure)
(define sr.function-external
  [ev-function External _ _ _ _] -> External
  _ -> missing)
(define sr.function-module
  [ev-function _ Module _ _ _] -> Module
  _ -> missing)
(define sr.function-name
  [ev-function _ _ Name _ _] -> Name
  _ -> missing)
(define sr.map-fold-after-callback
  [ok Acc] Files Function More Context Fuel ->
    (sr.map-fold-pairs Files Function More Acc Context Fuel)
  Result _ _ _ _ _ -> Result)

(define sr.after-bind
  [ok Value] Binders Body Env Files Module Context Fuel ->
    (sr.eval Body (sc.bind-results Binders [Value] Env) Files Module Context Fuel)
  [values Values] Binders Body Env Files Module Context Fuel ->
    (sr.eval Body (sc.bind-results Binders Values Env) Files Module Context Fuel)
  Result _ _ _ _ _ _ _ -> Result)

\\ Match results are [matched bindings], no, or unknown. An unknown earlier
\\ clause blocks evaluation; it never falls through to a function_clause.
(define sr.match-pattern
  Pattern Value Context -> (sr.match-kind (sr.get Pattern "kind") Pattern Value Context))

(define sr.match-kind
  "var" Pattern Value _ -> [matched [[(sr.binder Pattern) Value]]]
  "integer" Pattern Value Context ->
    (sr.match-status (sr.equal [ev-int (sr.integer (sr.get Pattern "value"))]
                              Value Context true))
  "atom" Pattern Value Context ->
    (sr.match-status (sr.equal [ev-atom (sr.get Pattern "value")] Value Context true))
  "nil" _ [ev-nil] _ -> [matched []]
  "nil" _ Value Context -> (sr.constructor-mismatch nil Value Context)
  "cons" Pattern [ev-cons Head Tail] Context ->
    (sr.combine-match (sr.match-pattern (sr.get Pattern "head") Head Context)
                      (sr.match-pattern (sr.get Pattern "tail") Tail Context))
  "cons" _ Value Context -> (sr.constructor-mismatch cons Value Context)
  Kind Pattern Value Context -> (st.match-kind Kind Pattern Value Context))

(define sr.constructor-mismatch
  Constructor [ev-var Name] Context ->
    (let Shape (sr.shape [ev-var Name])
      (if (and (not (= Shape unknown)) (not (= Constructor Shape))) no
        (if (and (= (sr.refinement Name Context) nonlist)
                 (or (= Constructor nil) (= Constructor cons))) no
          (if (= (sr.integer-status [ev-var Name] Context) yes) no unknown))))
  _ Value Context ->
    (if (or (not (= (sr.shape Value) unknown))
            (= (sr.integer-status Value Context) yes)) no unknown))

(define sr.match-status
  yes -> [matched []]
  no -> no
  _ -> unknown)

(define sr.combine-match
  no _ -> no
  _ no -> no
  [matched Left] [matched Right] -> [matched (append Left Right)]
  _ _ -> unknown)

(define sr.match-patterns
  [] [] _ -> [matched []]
  [Pattern | Patterns] [Value | Values] Context ->
    (sr.combine-match (sr.match-pattern Pattern Value Context)
                      (sr.match-patterns Patterns Values Context))
  _ _ _ -> (sr.fail "case arity mismatch during evaluation"))

(define sr.eval-cases
  [] _ _ _ _ _ _ -> [blocked "no translated case applies"]
  [Case | More] Values Env Files Module Context Fuel ->
    (if (<= Fuel 0) [blocked "fuel-exhausted"]
      (sr.after-match (sr.match-patterns (sr.array (sr.get Case "patterns")) Values
                         (sc.pattern-match-context Env Context))
        Case More Values Env Files Module Context (- Fuel 1))))

(define sr.after-match
  [matched Bindings] Case _ _ Env Files Module Context Fuel ->
    (sr.eval (sr.get Case "body") (append Bindings Env) Files Module Context Fuel)
  no _ More Values Env Files Module Context Fuel ->
    (sr.eval-cases More Values Env Files Module Context Fuel)
  _ _ _ _ _ _ _ _ _ -> [blocked "earlier pattern is undecidable"])

\\ Successful evaluation of andalso entails both operands returned
\\ true. This projection only constructs a claim from a validated source body.
(define sr.andalso-operand
  Files Module Name Args Side ->
    (if (and (element? Side ["left" "right"])
             (and (not (sr.runtime-builtin? Module Name (length Args)))
                  (sr.has-def? Files Module Name (length Args))))
      (let Definition (sr.lookup-def Files Module Name (length Args))
           Body (sr.get Definition "body")
        (let Env (sr.environment (sr.array (sr.get Definition "params")) Args)
          (sc.andalso-projection (sr.get Body "kind") Body Module Env Side)))
      missing))

(define sr.andalso-path
  Files Module Name Args Path ->
    (if (and (not (sr.runtime-builtin? Module Name (length Args)))
             (sr.has-def? Files Module Name (length Args)))
      (let Definition (sr.lookup-def Files Module Name (length Args))
           Params (sr.array (sr.get Definition "params"))
           Env (sr.environment Params Args)
           Body (sr.get Definition "body")
        (sc.andalso-path Body Module Env Path))
      missing))

(define sr.direct-return-claim
  "local_call" Node Module Env ->
    [returns Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) [ev-atom "true"]]
  "remote_call" Node _ Env ->
    [returns (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) [ev-atom "true"]]
  _ _ _ _ -> missing)

\\ Only definitive execution results discharge an impossible premise.
\\ An unknown variable, unsupported operation, or exhausted evaluator cannot.
(define sr.definitely-not-true?
  [ok Value] Context -> (= (sr.equal Value [ev-atom "true"] Context true) no)
  [error _ _] _ -> true
  _ _ -> false)
