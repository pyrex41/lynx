\\ A fixed certificate checker for the pure fragment of Lynx's actual leanJ.
\\ Certificates are inert data. No eval, datatype rule, supplied axiom, or
\\ successful comparison of suspended computations is a proof rule.
\\ The theorem remains forall original dynamic Term parameters,
\\ requires = ok true -> ensures = ok true.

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
         ApplyPurityOK (if (= Dispatches jtrue)
                   (sk.require (= Purity "pure") "dispatching law helpers must be pure")
                   true)
         Module (sk.resolve Files File Name Arity)
         Definition (sr.lookup-def Files Module Name Arity)
         DefinitionPurity (sk.require (= (sr.get Definition "purity") Purity)
                                      "law helper purity marker does not match its definition")
         DefinitionDispatches (sk.require (= (sr.get-or Definition "dispatches" jfalse) Dispatches)
                                          "law helper dispatches marker does not match its definition")
         ApplyOK (if (= Dispatches jtrue)
                   (sk.require (sk.apply-helper? Files Module)
                               "dispatching helper requires a pure apply dispatcher table")
                   true)
         [Module Name]))

(define sk.apply-helper?
  Files Module ->
    (and (= (sr.get-or (sk.file Files Module) "dispatcher_purity" "") "apply")
         (= (st.fun-table-count Files) 1)
         (not (= (st.fun-keys Files) []))))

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
                   (and (= (sk.helper-dispatches Files Requirement Params) jfalse)
                     (or (= (sk.helper-dispatches Files Expectation Params) jfalse)
                       (= (sr.get-or Declaration "table" missing) "Erlang.program.fun_table")))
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
  [value [ev-cons [ev-var Head] [ev-var Tail]]] _ Refinements ->
    [ev-cons (sk.argument Head Refinements) (sk.argument Tail Refinements)]
  _ Name _ -> [ev-var Name])

(define sk.arguments
  [] _ -> []
  [Name | More] Refinements ->
    [(sk.argument Name Refinements) | (sk.arguments More Refinements)])

(define sk.eval-helper
  Files [Module Name] Params Refinements ->
    (sr.eval-call Files Module Name (sk.arguments Params Refinements) Refinements 1000))

\\ In the accepted apply subset, validated table entries are all pure and do
\\ not dispatch again. Lean's Dispatcher.pure therefore calls them at depth
\\ zero and at every larger depth without consuming `inner`.
(define sk.apply-depth
  Files ->
    (if (and (= (st.fun-table-count Files) 1)
             (not (= (st.fun-keys Files) []))) 0 missing))

(define sk.eval-apply-helper
  Files [Module Name] ->
    (sr.eval-call Files Module Name [] [[apply-dispatch] ] 1000))

(define sk.law-dispatches?
  Files [law _ Params Requirement Expectation] ->
    (or (= (sk.helper-dispatches Files Expectation Params) jtrue)
        (= (sk.helper-dispatches Files Requirement Params) jtrue)))

(define sk.returned-true?
  [ok [ev-atom "true"]] -> true
  _ -> false)

\\ Universal, on-demand exploration of every reachable map iteration order.
\\ Each recursive call re-evaluates the original zero-arity helper. A missing
\\ choice is the only condition that branches; every leaf must return true.
(define sk.map-orders
  Files [Module Name] none Expectation ->
    (sk.map-orders-eval Files Module Name [ensures Expectation] [[map-order-search]] 512 1000)
  Files [Module Name] Requirement Expectation ->
    (let Stage (if (= Requirement none) [ensures Expectation]
                   [requires Requirement Expectation])
      (sk.map-orders-eval Files Module Name Stage [[map-order-search]] 512 1000)))
(define sk.map-orders-eval
  Files Module Name Stage Context Remaining Fuel ->
    (if (or (<= Remaining 0) (<= Fuel 0)) [failed budget]
      (let Result (sk.map-orders-result (sk.map-orders-stage Files Stage Context Fuel)
                    Files Module Name Stage Context (- Remaining 1) Fuel)
        (sk.map-orders-charge Result))))
(define sk.map-orders-stage
  Files [requires [ReqModule ReqName] [EnsModule EnsName]] Context Fuel ->
    (sr.eval-call Files ReqModule ReqName [] Context Fuel)
  Files [ensures [Module Name]] Context Fuel ->
    (sr.eval-call Files Module Name [] Context Fuel))
(define sk.map-orders-charge
  [checked Runs] -> [checked (+ 1 Runs)]
  [failed Reason] -> [failed Reason]
  _ -> [failed evaluator])
(define sk.map-orders-result
  [need-map-order Key Visible] Files Module Name Stage Context Remaining Fuel ->
    (if (> (length Visible) 6) [failed map-size]
      (let Permutations (st.map-permutations Visible)
        (sk.map-orders-branches Permutations Key Files Module Name Stage Context Remaining Fuel 0)))
  Result Files Module Name [requires Req Ensure] Context Remaining Fuel ->
    (sk.map-orders-requirement Result Files Module Name Req Ensure Context Remaining Fuel)
  [ok [ev-atom "true"]] _ _ _ [ensures _] _ _ _ -> [checked 0]
  [ok _] _ _ _ [ensures _] _ _ _ -> [failed false]
  [blocked Message] _ _ _ _ _ _ _ -> [failed [blocked Message]]
  [error _ _] _ _ _ _ _ _ _ -> [failed error]
  [ok _] _ _ _ _ _ _ _ -> [failed unexpected]
  _ _ _ _ _ _ _ _ -> [failed leaf])
(define sk.map-orders-requirement
  [ok Value] Files Module Name Req Ensure Context Remaining Fuel ->
    (let Truth (sr.equal Value [ev-atom "true"] Context true)
      (if (= Truth yes) (sk.map-orders-ensure Files Module Name Ensure Context Remaining Fuel)
        (if (sr.definitely-not-true? [ok Value] Context) [checked 0]
          [failed undecided-requirement])))
  [error Class Reason] _ _ _ _ _ _ _ _ ->
    (if (sr.definitely-not-true? [error Class Reason] []) [checked 0]
      [failed error-requirement])
  [blocked Message] _ _ _ _ _ _ _ _ -> [failed [blocked Message]]
  [error _ _] _ _ _ _ _ _ _ _ -> [failed error]
  _ _ _ _ _ _ _ _ _ -> [failed invalid-requirement])
(define sk.map-orders-ensure
  Files Module Name Ensure Context Remaining Fuel ->
    (if (<= Remaining 0) [failed branch-budget]
      (let Result (sk.map-orders-result
                    (sk.map-orders-stage Files [ensures Ensure] Context Fuel)
                    Files Module Name [ensures Ensure] Context (- Remaining 1) Fuel)
        (sk.map-orders-charge Result))))
(define sk.map-orders-branches
  [] _ _ _ _ _ _ _ _ Used -> [checked Used]
  [Permutation | More] Key Files Module Name Stage Context Remaining Fuel Used ->
    (if (<= Remaining 0) [failed branch-budget]
      (let Result (sk.map-orders-eval Files Module Name
                     Stage [[map-order-assignment Key Permutation] | Context] Remaining Fuel)
        (sk.map-orders-next Result More Key Files Module Name Stage Context Remaining Fuel Used))))
(define sk.map-orders-next
  [checked ChildRuns] More Key Files Module Name Stage Context Remaining Fuel Used ->
    (let NextRemaining (- Remaining ChildRuns)
      (if (<= NextRemaining 0) [failed branch-budget]
        (let Rest (sk.map-orders-branches More Key Files Module Name Stage Context
                      NextRemaining Fuel (+ Used ChildRuns))
          (sk.map-orders-accumulate Rest))))
  [failed Reason] _ _ _ _ _ _ _ _ _ _ -> [failed Reason]
  _ _ _ _ _ _ _ _ _ _ _ -> [failed child])
(define sk.map-orders-accumulate
  [checked Runs] -> [checked Runs]
  [failed Reason] -> [failed Reason]
  _ -> [failed branch])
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

\\ The induction hypothesis is constructed from the resolved source law. Only
\\ the selected original parameter changes, and only to the fresh tail.
(define sk.tail-args
  [] _ _ _ -> []
  [Variable | More] Variable Tail Refinements ->
    [[ev-var Tail] | (sk.tail-args More Variable Tail Refinements)]
  [Param | More] Variable Tail Refinements ->
    [(sk.argument Param Refinements) | (sk.tail-args More Variable Tail Refinements)])

\\ Sequential laws are checked only by direct closed execution. In particular,
\\ pure return facts and induction are not sound for stateful computations.
(define sk.rule
  Files Law Checked Refinements Context Proof ->
    (if (ss.effectful-files? Files)
      (sk.sequential-rule Files Law Refinements Proof)
      (if (sk.law-dispatches? Files Law)
        (sk.apply-rule Files Law Refinements Proof)
        (sk.pure-rule Files Law Checked Refinements Context Proof))))

(define sk.apply-rule
  Files [law _ [] none Expectation] [] [apply-normalize] ->
    (and (= (sk.helper-dispatches Files Expectation []) jtrue)
      (let Depth (sk.apply-depth Files)
        (and (= Depth 0)
          (sk.returned-true? (sk.eval-apply-helper Files Expectation)))))
  _ _ _ _ -> false)

(define sk.sequential-rule
  Files [law _ [] _ Expectation] [] [normalize] ->
    (sk.returned-true? (ss.helper Files Expectation))
  Files [law _ [] Requirement _] [] [vacuous] ->
    (and (not (= Requirement none))
      (sr.definitely-not-true? (ss.helper Files Requirement) []))
  _ _ _ _ -> false)

(define sk.pure-rule
  Files [law [_ _ 0] [] Requirement Expectation] _ [] [] [all-map-orders] ->
    (and (= (sk.helper-dispatches Files Requirement []) jfalse)
      (and (= (sk.helper-dispatches Files Expectation []) jfalse)
        (sk.map-orders-verified? (sk.map-orders Files Expectation Requirement Expectation))))
  Files [law _ Params Requirement Expectation] _ Refinements Context [returns Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
      (sj.check-context Files (sk.return-allowed Premise Conclusion)
        (append Refinements (sk.bound-parameters Params)) Context
        (sk.return-goal Premise Conclusion) Proof))
  Files [law _ Params _ Expectation] _ Refinements _ [normalize] ->
    (and (= (sk.helper-dispatches Files Expectation Params) jfalse)
         (sk.returned-true? (sk.eval-helper Files Expectation Params Refinements)))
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
    [cases-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (sk.list-branches Files [law Key Params Requirement Expectation]
      Params Checked Refinements Context Context
      Variable Head Tail NilProof ConsProof OtherProof)
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [induct-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (and (element? Variable Params)
      (let Args (sk.tail-args Params Variable Tail Refinements)
           Conclusion (sk.return-proposition Expectation Args)
           Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
           IH (sk.return-goal Premise Conclusion)
        (sk.list-branches Files [law Key Params Requirement Expectation]
          Params Checked Refinements Context [IH | Context]
          Variable Head Tail NilProof ConsProof OtherProof)))
  _ Law Checked _ _ [use Module Name Arity] ->
    (sk.prior? [Module Name Arity] (sk.statement Law) Checked)
  _ _ _ _ _ _ -> false)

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

(define sk.verify-laws
  _ [] _ _ -> []
  Files [[law Key Params Requirement Expectation] | More] Certificates Checked ->
    (let Law [law Key Params Requirement Expectation]
         Certificate (sk.certificate Key Certificates)
         Valid (sk.require (sk.rule Files Law Checked [] [] Certificate)
                           (sk.failure Key))
         [Key | (sk.verify-laws Files More Certificates
                  [[Key (sk.statement Law)] | Checked])]))

(define sk.verify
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
