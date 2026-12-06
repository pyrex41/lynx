\\ A fixed certificate checker for Lynx's supported leanJ fragments.
\\ Certificates are inert data. No eval, datatype rule, supplied axiom, or
\\ successful comparison of suspended computations is a proof rule.
\\ Pure and sequential rules preserve the theorem's original parameters and
\\ implication. Closed concurrency rules check the requested law separately.

(define sk.require
  true _ -> true
  _ Message -> (simple-error Message))

(define sk.name?
  Name -> (and (string? Name) (not (= Name ""))))

(define sk.names?
  [] -> true
  [Name | More] ->
    (and (sk.name? Name) (and (not (element? Name More)) (sk.names? More)))
  _ -> false)

(define sk.field-keys
  [] -> []
  [[Name _] | More] -> [Name | (sk.field-keys More)]
  _ -> (simple-error "malformed JSON object"))

(define sk.allowed-keys?
  [] _ -> true
  [Key | More] Allowed ->
    (and (element? Key Allowed) (sk.allowed-keys? More Allowed)))

(define sk.fields!
  [jo Entries] Allowed ->
    (let Keys (sk.field-keys Entries)
      (sk.require (and (sk.names? Keys) (sk.allowed-keys? Keys Allowed))
                  "unknown or repeated law field"))
  _ _ -> (simple-error "expected a law object"))

(define sk.file-modules
  [] -> []
  [File | More] -> [(sr.get File "module") | (sk.file-modules More)])

(define sk.file
  [File | More] Module ->
    (if (= (sr.get File "module") Module) File (sk.file More Module))
  [] _ -> (simple-error "unknown law module"))

(define sk.concat-chars
  [] -> ""
  [Char | More] -> (cn Char (sk.concat-chars More)))

(define sk.parent-reversed
  ["s" "w" "a" "l" "." | More] -> (sk.concat-chars (reverse More))
  _ -> (simple-error "law modules must use Lynx's source-module.laws namespace"))

\\ Resolve the helper named in the original theorem, never a certificate.
\\ Local definitions take precedence. Lynx's translator puts laws in the
\\ source module's .laws namespace; Lean imports do not open other namespaces.
(define sk.resolve
  Files File Name Arity ->
    (let Module (sr.get File "module")
      (if (sr.has-def? Files Module Name Arity) Module
          (let Parent (sk.parent-reversed (reverse (explode Module)))
               Imported (sk.require (element? Parent (sr.array (sr.get File "imports")))
                                    "law source module must be explicitly imported")
               Exists (sk.require (sr.has-def? Files Parent Name Arity)
                                  "law helper was not found in its original source module")
               Parent))))

(define sk.helper
  Files File Helper Arity ->
    (let FieldsOK (sk.fields! Helper ["name" "purity" "dispatches"])
         Name (sr.get Helper "name")
         NameOK (sk.require (sk.name? Name) "invalid law helper name")
         Purity (sr.get Helper "purity")
         PurityOK (sk.require (element? Purity ["pure" "sequential"])
                              "unsupported law helper purity")
         Dispatches (sr.get-or Helper "dispatches" jfalse)
         DispatchesOK (sk.require (element? Dispatches [jtrue jfalse])
                                  "law helper dispatches marker must be boolean")
         Module (sk.resolve Files File Name Arity)
         Definition (sr.lookup-def Files Module Name Arity)
         DefinitionPurity (sk.require (= (sr.get Definition "purity") Purity)
                                      "law helper purity marker does not match its definition")
         DefinitionDispatches (sk.require (= (sr.get-or Definition "dispatches" jfalse) Dispatches)
                                          "law helper dispatches marker does not match its definition")
         ApplyOK (if (= Dispatches jtrue)
                   (sk.require (sk.dispatch-helper? Files Module)
                               "dispatching helper requires an apply or sequential dispatcher table")
                   true)
         [Module Name]))

(define sk.apply-helper?
  Files Module ->
    (and (= (sr.get-or (sk.file Files Module) "dispatcher_purity" "") "apply")
         (= (st.fun-table-count Files) 1)
         (not (= (st.fun-keys Files) []))))

(define sk.dispatch-helper?
  Files Module -> (and (sk.dispatch-table? Files)
    (element? (sr.get-or (sk.file Files Module) "dispatcher_purity" "") ["apply" "sequential"])))

(define sk.helper-dispatches
  _ none _ -> jfalse
  Files [Module Name] Params ->
    (sr.get-or (sr.lookup-def Files Module Name (length Params)) "dispatches" jfalse))

(define sk.requirement
  _ _ missing _ -> none
  Files File Helper Arity -> (sk.helper Files File Helper Arity))

(define sk.proof-field!
  Proof ->
    (let FieldsOK (sk.fields! Proof ["source" "indentation" "span"])
      (sk.require (string? (sr.get Proof "source")) "law proof source must be a string")))

(define sk.law
  Files File Declaration ->
    (let FieldsOK
           (sk.fields! Declaration
             ["kind" "name" "params" "requires" "ensures" "proof" "span" "trust" "table"])
         TrustOK (sk.require (= (sr.get-or Declaration "trust" "kernel") "kernel")
                             "native-trusting laws are not supported by the Shen checker")
         Module (sr.get File "module")
         Name (sr.get Declaration "name")
         NameOK (sk.require (sk.name? Name) "invalid theorem name")
         Params (sr.array (sr.get Declaration "params"))
         ParamsOK (sk.require (sk.names? Params) "theorem parameters must be distinct names")
         Arity (length Params)
         Requirement (sk.requirement Files File (sr.get-or Declaration "requires" missing) Arity)
         Expectation (sk.helper Files File (sr.get Declaration "ensures") Arity)
         TableOK (sk.require
                   (or (= (sr.get-or Declaration "table" missing) missing)
                       (= (sr.get Declaration "table") "Erlang.program.fun_table"))
                   "law function table must be Erlang.program.fun_table")
         DispatchTableOK (sk.require
                   (or (and (= (sk.helper-dispatches Files Requirement Params) jfalse)
                            (= (sk.helper-dispatches Files Expectation Params) jfalse))
                       (= (sr.get-or Declaration "table" missing) "Erlang.program.fun_table"))
                   "dispatching law helper requires Erlang.program.fun_table")
         ProofOK (sk.proof-field! (sr.get Declaration "proof"))
         [law [Module Name Arity] Params Requirement Expectation]))

(define sk.declarations
  _ _ [] -> []
  Files File [Declaration | More] ->
    (if (= (sr.get Declaration "kind") "theorem")
        [(sk.law Files File Declaration) | (sk.declarations Files File More)]
        (sk.declarations Files File More)))

(define sk.laws
  _ [] -> []
  Files [File | More] ->
    (append (sk.declarations Files File (sr.array (sr.get File "contents")))
            (sk.laws Files More)))

(define sk.keys
  [] -> []
  [[law Key _ _ _] | More] -> [Key | (sk.keys More)])

(define sk.unique?
  [] -> true
  [Value | More] -> (and (not (element? Value More)) (sk.unique? More))
  _ -> false)

(define sk.certificate-keys
  [] -> []
  [[Module Name Arity _] | More] ->
    (let NamesOK (sk.require (and (sk.name? Module) (sk.name? Name))
                            "invalid proof table name")
         ArityOK (sk.require (and (number? Arity) (>= Arity 0))
                            "invalid proof table arity")
         [[Module Name Arity] | (sk.certificate-keys More)])
  _ -> (simple-error "proof entries must contain module, name, arity, and certificate"))

(define sk.same-keys?
  [] [] -> true
  [Key | More] Others ->
    (and (element? Key Others) (sk.same-keys? More (remove Key Others)))
  _ _ -> false)

(define sk.certificate
  [Module Name Arity] [[Module Name Arity Certificate] | _] -> Certificate
  Key [_ | More] -> (sk.certificate Key More)
  _ [] -> (simple-error "missing proof certificate"))

\\ Constructor refinements carry actual symbolic arguments, not assumptions
\\ supplied to the evaluator by a certificate.
(define sk.argument
  Name Refinements ->
    (sk.expand-constructor (sr.refinement Name Refinements) Name Refinements))

(define sk.expand-constructor
  [value [ev-nil]] _ _ -> [ev-nil]
  [value [ev-atom Atom]] _ _ -> [ev-atom Atom]
  [value [ev-var Target]] _ _ -> [ev-var Target]
  [value [ev-cons [ev-var Head] [ev-var Tail]]] _ Refinements ->
    [ev-cons (sk.argument Head Refinements) (sk.argument Tail Refinements)]
  [tuple-fields Names] _ Refinements -> [ev-tuple (sk.arguments Names Refinements)]
  [map-fields Names] _ Refinements ->
    [ev-map (sk.map-field-arguments Names Refinements)]
  Status Name Refinements -> (sk.singleton-argument Name (sn.integer-singleton Name Refinements))
    where (element? Status [integer negative-integer nonnegative-integer])
  _ Name _ -> [ev-var Name])

(define sk.map-field-arguments
  [] _ -> []
  [Name | More] Refinements ->
    [[ [ev-atom Name] (sk.argument Name Refinements)] |
      (sk.map-field-arguments More Refinements)])

(define sk.singleton-argument
  _ [integer-value Value] -> [ev-int Value]
  Name _ -> [ev-var Name])

(define sk.arguments
  [] _ -> []
  [Name | More] Refinements ->
    [(sk.argument Name Refinements) | (sk.arguments More Refinements)])

(define sk.eval-helper
  Files [Module Name] Params Refinements ->
    (sr.eval-call Files Module Name (sk.arguments Params Refinements) Refinements 1000))

(define sk.dispatch-table?
  Files -> (and (= (st.fun-table-count Files) 1) (not (= (st.fun-keys Files) []))))

(define sk.scoped-apply-table?
  Files -> (and (sk.dispatch-table? Files) (sk.scoped-apply-entries? Files (st.fun-keys Files))))

(define sk.scoped-apply-entries?
  _ [] -> true
  Files [[Module Name Arity] | More] ->
    (let Entry (st.find-fun-entry Module Name (st.count-decimal Arity "0") Files)
      (and (not (= Entry missing))
        (and (trap-error (st.apply-fun-entry! Entry Files [[nested-pure-dispatch]])
                        (/. Error false))
             (sk.scoped-apply-entries? Files More)))))

(define sk.eval-apply-helper
  Files [Module Name] ->
    (sr.eval-call Files Module Name [] [[apply-dispatch] [nested-pure-dispatch]] 1000))

\\ The accepted parameterized apply schema is a structural-list map theorem:
\\ requires is `proper_list(Input) andalso lists:member(Callback, Functions)`;
\\ ensures binds `map(Input, Callback)` and checks `is_list` of that result.
\\ The return judgment proves a stronger existential witness by induction.
(define sk.apply-map-name
  Files [Module EnsureName] [ListParam Callback] ->
    (let Definition (sr.lookup-def Files Module EnsureName 2)
         SourceParams (sr.binders (sr.array (sr.get Definition "params")))
      (if (= (length SourceParams) 2)
        (sk.apply-map-result (sk.apply-map-body Files Module SourceParams
                               (sr.get Definition "body")))
        missing))
  _ _ _ -> missing)
(define sk.apply-map-result
  [found Name] -> (if (string? Name) Name missing)
  _ -> missing)
(define sk.apply-map-body
  Files Module SourceParams Node ->
    (if (= (sr.get Node "kind") "bind")
      (sk.apply-map-bind Files Module SourceParams Node)
      missing))
(define sk.apply-map-bind
  Files Module SourceParams Node ->
    (let Vars (sr.array (sr.get Node "vars"))
         Computation (sr.get Node "computation")
         CallArgs (sr.array (sr.get Computation "args"))
      (if (and (= (length Vars) 1) (= (sr.get Computation "kind") "local_call"))
        (if (and (= (length CallArgs) 2)
                 (and (= (sr.binder (hd CallArgs)) (hd SourceParams))
                      (= (sr.binder (hd (tl CallArgs))) (hd (tl SourceParams)))))
          (sk.apply-map-check Files Module (sr.get Computation "name")
            (sr.binder (hd Vars)) (sr.get Node "body"))
          missing)
        missing)))
(define sk.apply-map-check
  Files Module MapName ResultBinder Check ->
    (let Args (sr.array (sr.get Check "args"))
         MapDef (sr.lookup-def Files Module MapName 2)
      (if (and (= (sr.get Check "kind") "remote_call")
               (and (= (sr.get Check "module") "Erlang.erlang")
                 (and (= (sr.get Check "name") "is_list")
                   (and (= (length Args) 1)
                     (= (sr.binder (hd Args)) ResultBinder)))))
        (if (and (= (sr.get MapDef "purity") "pure")
                 (= (sr.get-or MapDef "dispatches" jfalse) jtrue))
          [found MapName] missing)
        missing)))

(define sk.apply-map-candidates
  Files [RequirementModule RequirementName] Params ->
    (let Args (sk.arguments Params [])
         Left (sr.andalso-operand Files RequirementModule RequirementName Args "left")
         Right (sr.andalso-operand Files RequirementModule RequirementName Args "right")
      (sk.apply-map-candidates-shaped Files [RequirementModule RequirementName] Params Args Left Right)))
(define sk.apply-map-candidates-shaped
  Files [RequirementModule _] [ListParam Callback] [[ev-var ListParam] [ev-var Callback]]
    [returns RequirementModule ProperName [[ev-var ListParam]] [ev-atom "true"]]
    [returns "Erlang.lists" "member"
      [[ev-var Callback] FunctionList] [ev-atom "true"]] ->
    (if (sj.simple-list-predicate? Files RequirementModule ProperName)
      (let Candidates (sj.member-candidate-list Files FunctionList [])
        (if (and (not (= Candidates missing))
                 (and (not (= Candidates [])) (<= (length Candidates) 16)))
          Candidates missing))
      missing)
  _ _ _ _ _ _ -> missing)

(define sk.apply-map-shape?
  Files [law _ Params Requirement Expectation] ->
    (let MapName (sk.apply-map-name Files Expectation Params)
         Candidates (if (= Requirement none) missing
                       (sk.apply-map-candidates Files Requirement Params))
      (and (not (= MapName missing))
        (and (not (= Candidates missing))
          (and (= (length Params) 2)
            (not (= (hd Params) (hd (tl Params)))))))))

(define sk.apply-map-goal
  [law [_ _ _] Params [RequirementModule RequirementName] [EnsureModule EnsureName]] MapName ->
    (let Input "__shen_apply_input"
         Callback (hd (tl Params))
         Args [[ev-var Input] [ev-var Callback]]
         Req [returns RequirementModule RequirementName Args [ev-atom "true"]]
         MapReturn [returns EnsureModule MapName Args [ev-var "__shen_mapped"]]
         Ens [returns EnsureModule EnsureName Args [ev-atom "true"]]
      [forall Input [implies Req [exists "__shen_mapped" [and MapReturn Ens]]]]))

(define sk.law-dispatches?
  Files [law _ Params Requirement Expectation] ->
    (or (= (sk.helper-dispatches Files Expectation Params) jtrue)
        (= (sk.helper-dispatches Files Requirement Params) jtrue)))

(define sk.returned-true?
  [ok [ev-atom "true"]] -> true
  _ -> false)

\\ Explore each reachable order before accepting the original closed law.
\\ Each helper call costs one evaluation, including a call that asks for
\\ a missing order. Both helpers see the same assignments.
(define sk.map-orders
  Files Requirement Expectation Context ->
    (let Stage (if (= Requirement none) [ensures Expectation]
                   [requires Requirement Expectation])
      (sk.map-orders-eval Files Stage [[map-order-search] | Context] 512)))
(define sk.map-orders-eval
  _ _ _ Remaining -> [failed budget] where (<= Remaining 0)
  Files Stage Context Remaining ->
    (sk.map-orders-charge
      (sk.map-orders-result (sk.map-orders-call Files Stage Context)
        Files Stage Context (- Remaining 1))))
(define sk.map-orders-call
  Files [requires Helper _] Context -> (sk.order-helper Files Helper requires Context)
  Files [ensures Helper] Context -> (sk.order-helper Files Helper ensures Context))
(define sk.order-helper
  Files Helper Stage Context ->
    (let Dispatch (if (= (sk.helper-dispatches Files Helper []) jtrue)
                       (sk.sequential-dispatch-context Files Helper) [])
      (ss.helper-orders Files Helper Stage (append Dispatch Context)))
    where (element? [dictionary-orders] Context)
  Files [Module Name] _ Context -> (sr.eval-call Files Module Name [] Context 1000))
(define sk.map-orders-charge
  [checked Runs] -> [checked (+ 1 Runs)]
  Failure -> Failure)
(define sk.map-orders-result
  [need-map-order Key Visible] Files Stage Context Remaining ->
    (if (> (length Visible) 6) [failed map-size]
      (sk.map-orders-branches (st.map-permutations Visible)
        Key Files Stage Context Remaining 0))
  [ok [ev-atom "true"]] Files [requires _ Expectation] Context Remaining ->
    (sk.map-orders-eval Files [ensures Expectation] Context Remaining)
  Result _ [requires _ _] Context _ ->
    (if (sr.definitely-not-true? Result Context) [checked 0] [failed requirement])
  [ok [ev-atom "true"]] _ [ensures _] _ _ -> [checked 0]
  _ _ _ _ _ -> [failed expectation])
(define sk.map-orders-branches
  [] _ _ _ _ _ Used -> [checked Used]
  [Order | More] Key Files Stage Context Remaining Used ->
    (let Result (sk.map-orders-eval Files Stage
                   [[map-order-assignment Key Order] | Context] Remaining)
      (sk.map-orders-next Result More Key Files Stage Context Remaining Used)))
(define sk.map-orders-next
  [checked ChildRuns] More Key Files Stage Context Remaining Used ->
    (sk.map-orders-branches More Key Files Stage Context
      (- Remaining ChildRuns) (+ Used ChildRuns))
  Failure _ _ _ _ _ _ _ -> Failure)
(define sk.map-orders-verified?
  [checked _] -> true
  _ -> false)

(define sk.refined?
  _ [] -> false
  Name [[Name _] | _] -> true
  Name [_ | More] -> (sk.refined? Name More))

\\ Identical helper identities and parameter positions give the same
\\ universally quantified statement, independently of binder spelling.
(define sk.fresh?
  Name Params Refinements ->
    (and (not (element? Name Params)) (not (sk.refined? Name Refinements))))

(define sk.statement
  [law [_ _ Arity] _ Requirement Expectation] -> [Arity Requirement Expectation])

(define sk.prior?
  Key Statement [[Key Statement] | _] -> true
  Key Statement [_ | More] -> (sk.prior? Key Statement More)
  _ _ [] -> false)

(define sk.failure
  [Module Name Arity] ->
    (cn "certificate does not prove the original Lynx theorem: "
        (cn Module (cn "." (cn Name (cn "/" (str Arity)))))))

(define sk.unrefined-variable?
  Variable Params Refinements ->
    (let Status (sr.refinement Variable Refinements)
      (or (= Status bound)
          (and (= Status unknown) (element? Variable Params)))))

(define sk.bound-parameters
  [] -> []
  [Name | More] -> [[Name bound] | (sk.bound-parameters More)])

\\ Build both propositions from the original resolved law and its current
\\ constructor refinements. Certificate data cannot choose the theorem,
\\ arguments, evaluator context, or the calls permitted to be evaluated.
(define sk.return-proposition
  [Module Name] Args -> [returns Module Name Args [ev-atom "true"]])

(define sk.return-goal
  none Expectation -> Expectation
  Requirement Expectation -> [implies Requirement Expectation])

(define sk.return-allowed
  none Expectation -> [Expectation]
  Requirement Expectation -> [Requirement Expectation])

\\ Sequential laws use closed evaluation or an exact stateful schema. Pure
\\ return facts and induction do not carry over to computations with state.
(define sk.rule
  Files Law Checked Refinements Context Proof ->
    (if (ss.effectful-files? Files)
      (sk.sequential-rule Files Law Refinements Proof)
      (if (sk.law-dispatches? Files Law)
        (sk.apply-rule Files Law Refinements Proof)
        (sk.pure-rule Files Law Checked Refinements Context Proof))))

(define sk.apply-rule
  Files [law _ Params Requirement Expectation] Refinements
    [apply-returns-checked PureSpecs DispatchSpecs Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
       (and (sk.scoped-apply-table? Files)
        (and (sk.apply-return-helper? Files Requirement Params)
          (and (sk.apply-return-helper? Files Expectation Params)
            (and (sk.checked-pure-specs? Files PureSpecs)
              (and (sk.checked-dispatch-specs? Files DispatchSpecs)
                (sj.check-context Files
                  (append (sk.checked-dispatch-markers DispatchSpecs)
                    (append (sk.checked-pure-markers PureSpecs) (sk.return-allowed Premise Conclusion)))
                  (append Refinements (sk.bound-parameters Params)) [[apply-dispatch]]
                  (sk.return-goal Premise Conclusion) Proof)))))))
  Files [law _ Params Requirement Expectation] Refinements
    [apply-returns-pure Specs Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
       (and (sk.scoped-apply-table? Files)
        (and (sk.apply-return-helper? Files Requirement Params)
          (and (sk.apply-return-helper? Files Expectation Params)
            (and (sk.checked-pure-specs? Files Specs)
              (sj.check-context Files
                (append (sk.checked-pure-markers Specs) (sk.return-allowed Premise Conclusion))
                (append Refinements (sk.bound-parameters Params)) [[apply-dispatch]]
                (sk.return-goal Premise Conclusion) Proof))))))
  Files Law Refinements [cases-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (sk.list-branches Files Law (sk.law-parameters Law) [] Refinements [] []
      Variable Head Tail NilProof ConsProof OtherProof)
  Files [law _ Params Requirement _] Refinements [apply-vacuous] ->
     (and (sk.scoped-apply-table? Files)
      (and (not (= Requirement none))
        (and (sk.apply-return-helper? Files Requirement Params)
          (sr.definitely-not-true?
            (sr.eval-call Files (hd Requirement) (hd (tl Requirement))
              (sk.arguments Params Refinements)
              [[apply-dispatch] [nested-pure-dispatch] | Refinements] 1000)
            Refinements))))
  Files [law _ Params Requirement Expectation] Refinements [apply-returns Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
       (and (sk.scoped-apply-table? Files)
        (and (sk.apply-return-helper? Files Requirement Params)
          (and (sk.apply-return-helper? Files Expectation Params)
            (sj.check-context Files (sk.return-allowed Premise Conclusion)
              (append Refinements (sk.bound-parameters Params)) [[apply-dispatch]]
              (sk.return-goal Premise Conclusion) Proof)))))
  Files [law [_ _ 0] [] Requirement Expectation] [] [all-map-orders] ->
    (and (sk.dispatch-table? Files)
      (sk.map-orders-verified? (sk.map-orders Files Requirement Expectation
        [[apply-dispatch] [nested-pure-dispatch]])))
  Files [law Key [] Requirement Expectation] [] [apply-normalize] ->
    (sk.closed-apply Files [law Key [] Requirement Expectation] pure)
  Files [law Key Params Requirement Expectation] [] [apply-map-list Proof] ->
    (let EnsureModule (hd Expectation)
         EnsureName (hd (tl Expectation))
         Callback (hd (tl Params))
         Law [law Key Params Requirement Expectation]
         MapName (sk.apply-map-name Files Expectation Params)
         Shape (sk.apply-map-shape? Files Law)
      (and Shape
        (and (= (sk.helper-dispatches Files Expectation Params) jtrue)
          (and (= (sk.helper-dispatches Files Requirement Params) jfalse)
            (and (sk.dispatch-table? Files)
              (and (sk.apply-helper? Files EnsureModule)
                (and (not (element? "__shen_apply_input" Params))
                  (and (not (element? "__shen_mapped" Params))
                    (sj.check-context Files [validated-calls]
                      (sk.bound-parameters [Callback]) [[apply-dispatch]]
                      (sk.apply-map-goal Law MapName) Proof)))))))))
  _ _ _ _ -> false)

(define sk.law-parameters
  [law _ Params _ _] -> Params)

(define sk.apply-return-helper?
  _ none _ -> true
  Files [Module Name] Params ->
    (or (= (sk.helper-dispatches Files [Module Name] Params) jfalse)
        (sk.apply-helper? Files Module)))

\\ These markers grant permission to mention a call, not a return fact. Each
\\ named closure is checked independently and may not dispatch or use a
\\ sequential primitive. The checker, never the certificate, creates markers.
(define sk.checked-pure-specs?
  _ [] -> true
  Files [[Module Name Arity] | More] ->
    (and (string? Module)
      (and (string? Name)
        (and (integer? Arity)
          (and (>= Arity 0)
            (and (sk.checked-pure-function? Files Module Name Arity)
                 (sk.checked-pure-specs? Files More))))))
  _ _ -> false)

(define sk.checked-pure-function?
  Files Module Name Arity ->
    (if (sr.runtime-builtin? Module Name Arity)
      (and (not (ss.primitive? Module Name Arity))
         (not (st.callback-builtin? Module Name Arity)))
      (st.pure-closure! Files Module Name Arity [] false)))

(define sk.checked-pure-markers
  [] -> []
  [[Module Name Arity] | More] ->
    [[checked-pure Module Name Arity] | (sk.checked-pure-markers More)])

\\ Applied closures are separately checked against the validated module's
\\ dispatcher and recursive source purity. These authorize signatures only.
(define sk.checked-dispatch-specs?
  _ [] -> true
  Files [[Module Name Arity] | More] ->
    (and (string? Module)
      (and (string? Name)
        (and (integer? Arity)
          (and (>= Arity 0)
            (and (sk.apply-helper? Files Module)
              (and (st.pure-closure! Files Module Name Arity [] true)
                   (sk.checked-dispatch-specs? Files More)))))))
  _ _ -> false)

(define sk.checked-dispatch-markers
  [] -> []
  [[Module Name Arity] | More] ->
    [[checked-dispatch Module Name Arity] | (sk.checked-dispatch-markers More)])

(define sk.sequential-rule
  Files [law _ [Key Value] _ Expectation] _ [dictionary-roundtrip put_get] ->
    (and (= (sk.helper-dispatches Files Expectation [Key Value]) jfalse)
         (sd.dictionary-certificate? Files Expectation put_get))
  Files [law _ [Key] _ Expectation] _ [dictionary-roundtrip erase_get] ->
    (and (= (sk.helper-dispatches Files Expectation [Key]) jfalse)
         (sd.dictionary-certificate? Files Expectation erase_get))
  Files [law Key [] Requirement Expectation] [] [apply-normalize] ->
    (sk.closed-apply Files [law Key [] Requirement Expectation] sequential)
  Files [law _ [] Requirement Expectation] [] [all-dictionary-orders] ->
    (sk.map-orders-verified? (sk.map-orders Files Requirement Expectation [[dictionary-orders]]))
  Files [law _ [] _ Expectation] [] [normalize] ->
    (sk.returned-true? (ss.helper Files Expectation))
  Files [law _ [] Requirement _] [] [vacuous] ->
    (and (not (= Requirement none))
      (sr.definitely-not-true? (ss.helper Files Requirement) []))
  _ _ _ _ -> false)

(define sk.closed-apply
  Files [law Key [] Requirement Expectation] Mode ->
    (and (sk.law-dispatches? Files [law Key [] Requirement Expectation])
      (and (sk.dispatch-table? Files)
        (sk.apply-conditional Files Requirement Expectation Mode))))
(define sk.apply-conditional
  Files none Expectation Mode -> (sk.returned-true? (sk.apply-helper Files Expectation Mode))
  Files Requirement Expectation Mode ->
    (let Result (sk.apply-helper Files Requirement Mode)
      (if (sk.returned-true? Result) (sk.returned-true? (sk.apply-helper Files Expectation Mode))
        (sr.definitely-not-true? Result []))))
(define sk.apply-helper
  Files Helper pure -> (sk.eval-apply-helper Files Helper)
  Files Helper sequential ->
    (ss.helper-orders Files Helper deterministic (sk.sequential-dispatch-context Files Helper)))

(define sk.sequential-dispatch-context
  Files [Module _] -> (if (= (sr.get-or (sk.file Files Module) "dispatcher_purity" "") "sequential")
    [[sequential-dispatch] [apply-dispatch]] [[apply-dispatch] [nested-pure-dispatch]]))

(define sk.pure-rule
  Files [law [_ _ 0] [] Requirement Expectation] _ [] [] [all-map-orders] ->
    (and (= (sk.helper-dispatches Files Requirement []) jfalse)
      (and (= (sk.helper-dispatches Files Expectation []) jfalse)
        (sk.map-orders-verified? (sk.map-orders Files Requirement Expectation []))))
  Files [law _ Params Requirement Expectation] _ Refinements Context [returns Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
      (sj.check-context Files (sk.return-allowed Premise Conclusion)
        (append Refinements (sk.bound-parameters Params)) Context
        (sk.return-goal Premise Conclusion) Proof))
  Files [law _ Params _ Expectation] _ Refinements _ [normalize] ->
    (let Evaluated (sk.eval-helper Files Expectation Params Refinements)
         Result (and (= (sk.helper-dispatches Files Expectation Params) jfalse)
                     (sk.returned-true? Evaluated))
         Logged (if (and (not Result) (sj.explaining?))
                  (sj.explain-event (make-string "normalize-failed expectation=~A params=~A refinements=~A evaluated=~A" Expectation Params Refinements Evaluated))
                  true)
      Result)
  _ [law _ _ none _] _ _ _ [vacuous] -> false
  Files [law _ Params Requirement _] _ Refinements _ [vacuous] ->
    (sr.definitely-not-true? (sk.eval-helper Files Requirement Params Refinements) Refinements)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer Variable IntegerProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable integer] | Refinements] Context IntegerProof)
           (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable noninteger] | Refinements] Context OtherProof)))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-float Variable FloatProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable float] | Refinements] Context FloatProof)
           (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable nonfloat] | Refinements] Context OtherProof)))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer-sign Variable NegativeProof NonnegativeProof] ->
    (and (element? Variable Params)
      (and (= (sr.refinement Variable Refinements) integer)
        (and (sk.rule Files [law Key Params Requirement Expectation] Checked
               [[Variable negative-integer] | Refinements] Context NegativeProof)
             (sk.rule Files [law Key Params Requirement Expectation] Checked
               [[Variable nonnegative-integer] | Refinements] Context NonnegativeProof))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer-bound Variable Bound BelowProof AtLeastProof] ->
    (and (element? Variable Params)
      (and (= (sr.integer-status [ev-var Variable] Refinements) yes)
        (and (sr.decimal? Bound)
          (let Cut (sr.canonical-int Bound)
            (and (= (sn.integer-cut Variable Cut Refinements) unknown)
              (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                     [[integer-bound Variable Cut below] | Refinements] Context BelowProof)
                   (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[integer-bound Variable Cut at-least] | Refinements] Context AtLeastProof)))))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-remainder-bound Variable Divisor BelowProof AtLeastProof] ->
    (and (element? Variable Params)
      (and (sr.decimal? Divisor)
        (let A [ev-var Variable]
             B [ev-int (sr.canonical-int Divisor)]
             R [integer-trem A B]
          (and (= (sn.numeric "rem" [A B] Refinements) [ok [ev-var R]])
            (and (= (sn.integer-expression-cut [ev-var R] "1" Refinements) unknown)
              (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[integer-bound R "1" below] | Refinements] Context BelowProof)
                   (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[integer-bound R "1" at-least] | Refinements] Context AtLeastProof)))))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-remainder-bound Dividend Divisor Bound BelowProof AtLeastProof] ->
    (and (and (element? Dividend Params) (element? Divisor Params))
      (and (sr.decimal? Bound)
        (let A [ev-var Dividend]
             B [ev-var Divisor]
             Cut (sr.canonical-int Bound)
             R [integer-trem A B]
          (and (sn.division-operands? A B Refinements)
            (and (= (sn.integer-expression-cut [ev-var R] Cut Refinements) unknown)
              (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[integer-bound R Cut below] | Refinements] Context BelowProof)
                   (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[integer-bound R Cut at-least] | Refinements] Context AtLeastProof)))))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer-expression-relation Left Right BelowProof AtLeastProof] ->
    (and (sj.valid-value-in-scope? Left Refinements)
      (and (sj.valid-value-in-scope? Right Refinements)
        (and (sj.integer-witness? Left Refinements)
          (and (sj.integer-witness? Right Refinements)
            (let L (sj.normalize-value Left Refinements)
              (let R (sj.normalize-value Right Refinements)
                (and (not (sj.occurs? invalid-integer-expression [L R]))
                  (and (not (= L R))
                    (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                           [[integer-expression-relation L R below] | Refinements] Context BelowProof)
                         (sk.rule Files [law Key Params Requirement Expectation] Checked
                           [[integer-expression-relation L R at-least] | Refinements] Context AtLeastProof))))))))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer-parity Variable EvenProof OddProof] ->
    (and (element? Variable Params)
      (and (= (sr.integer-status [ev-var Variable] Refinements) yes)
        (and (= (sn.integer-parity Variable Refinements) unknown)
          (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                 [[integer-parity Variable "0"] | Refinements] Context EvenProof)
               (sk.rule Files [law Key Params Requirement Expectation] Checked
                 [[integer-parity Variable "1"] | Refinements] Context OddProof)))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-bitstring Variable AlignedProof UnalignedProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable binary] | Refinements] Context AlignedProof)
        (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[Variable unaligned-bitstring] | Refinements] Context UnalignedProof)
             (sk.rule Files [law Key Params Requirement Expectation] Checked
                      [[Variable nonbitstring] | Refinements] Context OtherProof))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-atom Variable Atom EqualProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (string? Atom)
        (and (not (sr.atom-excluded? Variable Atom Refinements))
          (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                 [[Variable [value [ev-atom Atom]]] | Refinements] Context EqualProof)
               (sk.rule Files [law Key Params Requirement Expectation] Checked
                 [[atom-excluded Variable Atom] | Refinements] Context OtherProof)))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-tuple Variable Fields TupleProof OtherProof] ->
    (sk.tuple-branches Files [law Key Params Requirement Expectation]
      Params Checked Refinements Context Variable Fields TupleProof OtherProof)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-map Variable Fields MapProof OtherProof] ->
    (sk.map-branches Files [law Key Params Requirement Expectation]
      Params Checked Refinements Context Variable Fields MapProof OtherProof)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (sk.list-branches Files [law Key Params Requirement Expectation]
      Params Checked Refinements Context Context
      Variable Head Tail NilProof ConsProof OtherProof)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [induct-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (and (element? Variable Params)
      (sk.list-induction Files [law Key Params Requirement Expectation]
        Checked Refinements Context Variable Head Tail NilProof ConsProof OtherProof))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [induct-paired-list Left Right LH LT RH RT NN NC NO CN CC CO Other] ->
    (sk.paired-list-induction Files [law Key Params Requirement Expectation]
      Checked Refinements Context Left Right LH LT RH RT NN NC NO CN CC CO Other)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [induct-list-field Tuple Field Head Tail NilProof ConsProof OtherProof] ->
    (and (element? Tuple Params)
      (and (sk.tuple-field? (sr.refinement Tuple Refinements) Field)
        (sk.list-induction Files [law Key Params Requirement Expectation]
          Checked Refinements Context Field Head Tail NilProof ConsProof OtherProof)))
  _ Law Checked _ _ [use Module Name Arity] ->
    (sk.prior? [Module Name Arity] (sk.statement Law) Checked)
  _ _ _ _ _ _ -> false)

(define sk.fresh-fields?
  [] _ _ -> true
  [Field | More] Params Refinements ->
    (and (sk.fresh? Field Params Refinements) (sk.fresh-fields? More Params Refinements)))

(define sk.tuple-branches
  Files Law Params Checked Refinements Context Variable Fields TupleProof OtherProof ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.names? Fields)
        (and (sk.fresh-fields? Fields Params Refinements)
          (and (sk.rule Files Law Checked
                 [[Variable [tuple-fields Fields]] | (append (sk.bound-parameters Fields) Refinements)]
                 Context TupleProof)
                (sk.rule Files Law Checked
                  [[Variable [not-tuple-arity (length Fields)]] | Refinements]
                  Context OtherProof))))))

\\ This split is over exact map key sets, not Elixir's partial map patterns:
\\ [map-fields Fields] means a map with exactly these atom keys and arbitrary
\\ values. [not-map-fields Fields] is its complement. It cannot decide a
\\ partial-key pattern, a nested pattern, or a guarded pattern.
(define sk.map-branches
  Files Law Params Checked Refinements Context Variable Fields MapProof OtherProof ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.names? Fields)
        (and (sk.fresh-fields? Fields Params Refinements)
          (and (sk.rule Files Law Checked
                 [[Variable [map-fields Fields]] |
                   (append (sk.bound-parameters Fields) Refinements)]
                 Context MapProof)
               (sk.rule Files Law Checked
                 [[Variable [not-map-fields Fields]] | Refinements]
                 Context OtherProof))))))

(define sk.tuple-field?
  [tuple-fields Fields] Field -> (element? Field Fields)
  _ _ -> false)

(define sk.list-induction
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    Variable Head Tail NilProof ConsProof OtherProof ->
    (let Args (sk.arguments Params [[Variable [value [ev-var Tail]]] | Refinements])
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
         IH (sk.return-goal Premise Conclusion)
      (sk.list-branches Files [law Key Params Requirement Expectation]
        Params Checked Refinements Context [IH | Context]
         Variable Head Tail NilProof ConsProof OtherProof)))

\\ Structural induction on the first Term, generalized over the second. All
\\ constructor combinations remain obligations, including improper tails.
\\ Only cons/cons gets the original goal at both exact tails.
(define sk.paired-list-induction
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    Left Right LH LT RH RT NN NC NO CN CC CO Other ->
    (and (element? Left Params)
      (and (element? Right Params)
        (and (not (= Left Right))
          (and (sk.unrefined-variable? Left Params Refinements)
            (and (sk.unrefined-variable? Right Params Refinements)
              (and (sk.names? [LH LT RH RT])
                (and (sk.fresh-fields? [LH LT RH RT] Params Refinements)
                  (let Law [law Key Params Requirement Expectation]
                       Args (sk.arguments Params
                         [[Left [value [ev-var LT]]] [Right [value [ev-var RT]]] | Refinements])
                       Conclusion (sk.return-proposition Expectation Args)
                       Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
                       IH (sk.return-goal Premise Conclusion)
                    (and (sk.list-branches Files Law Params Checked
                           [[Left [value [ev-nil]]] | Refinements] Context Context
                           Right RH RT NN NC NO)
                      (and (sk.list-branches Files Law Params Checked
                             [[LH bound] [LT bound]
                              [Left [value [ev-cons [ev-var LH] [ev-var LT]]]] | Refinements]
                             Context [IH | Context] Right RH RT CN CC CO)
                           (sk.rule Files Law Checked [[Left nonlist] | Refinements]
                             Context Other))))))))))))

\\ Fresh fields denote arbitrary Terms, including improper tails. The
\\ complement is every term that is neither nil nor cons.
(define sk.list-branches
  Files Law Params Checked Refinements Context ConsContext
    Variable Head Tail NilProof ConsProof OtherProof ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.names? [Head Tail])
        (and (sk.fresh? Head Params Refinements)
          (and (sk.fresh? Tail Params Refinements)
            (and (sk.rule Files Law Checked
                   [[Variable [value [ev-nil]]] | Refinements] Context NilProof)
              (and (sk.rule Files Law Checked
                     [[Head bound] [Tail bound]
                      [Variable [value [ev-cons [ev-var Head] [ev-var Tail]]]] | Refinements]
                     ConsContext ConsProof)
                   (sk.rule Files Law Checked
                     [[Variable nonlist] | Refinements] Context OtherProof))))))))

(define sk.explain-events
  [] -> true
  [Line | More] -> (do (pr (cn Line (n->string 10)) (sterror)) (sk.explain-events More)))

(define sk.explain
  Key Law Certificate ->
    (let Header (pr (make-string "lynx-explain: rejected law=~A certificate=~A statement=~A~%" Key Certificate Law) (sterror))
         Events (value *lynx-explain-log*)
         Shown (if (= Events [])
                 (pr (make-string "lynx-explain: no goal-level event; the failure is above sj.check-context and normalize (law shape or refinement helper)~%") (sterror))
                 (sk.explain-events Events))
      false))

(define sk.verify-laws
  _ [] _ _ -> []
  Files [[law Key Params Requirement Expectation] | More] Certificates Checked ->
    (let Law [law Key Params Requirement Expectation]
         Certificate (sk.certificate Key Certificates)
         Reset (sj.explain-reset)
         Result (sk.rule Files Law Checked [] [] Certificate)
         Explain (if (and (not Result) (sj.explaining?)) (sk.explain Key Law Certificate) true)
         Valid (sk.require Result
                           (sk.failure Key))
         [Key | (sk.verify-laws Files More Certificates
                  [[Key (sk.statement Law)] | Checked])]))

(define sk.verify-ensures
  Request Certificates ->
    (let SourceOK (sk.require (sr.validate Request) "invalid or unsupported leanJ program")
         Files (sr.files Request)
         ModulesOK (sk.require (sk.names? (sk.file-modules Files))
                              "request modules must be distinct names")
         Laws (sk.laws Files Files)
         Keys (sk.keys Laws)
         LawsOK (sk.require (and (not (= Laws [])) (sk.unique? Keys))
                           "request must contain distinct original theorems")
         CertificateKeys (sk.certificate-keys Certificates)
         TableOK (sk.require (and (sk.unique? CertificateKeys)
                                 (sk.same-keys? Keys CertificateKeys))
                            "proof table must cover exactly the original theorems")
         [verified (sk.verify-laws Files Laws Certificates [])]))

(define sk.verify
  Request Certificates ->
    (let Files (sr.files Request)
      (if (sk.root-law-files? "reaches" Files)
        (sk.closed-root-law "reaches" Request Certificates)
        (if (sk.root-law-files? "ensures" Files)
          (sk.closed-root-law "ensures" Request Certificates)
          (sk.verify-ensures Request Certificates)))))
