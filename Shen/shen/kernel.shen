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
         PureOK (sk.require
                  (and (= (sr.get Helper "purity") "pure")
                       (= (sr.get-or Helper "dispatches" jfalse) jfalse))
                  "Shen backend currently checks pure direct law helpers")
         Module (sk.resolve Files File Name Arity)
         [Module Name]))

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
             ["kind" "name" "params" "requires" "ensures" "proof" "span" "trust"])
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

(define sk.returned-true?
  [ok [ev-atom "true"]] -> true
  _ -> false)

\\ Only definitive execution results discharge an impossible premise.
\\ An unknown variable, unsupported operation, or exhausted evaluator cannot.
(define sk.definitely-not-true?
  [ok [ev-atom "false"]] -> true
  [error _ _] -> true
  _ -> false)

(define sk.refined?
  _ [] -> false
  Name [[Name _] | _] -> true
  Name [_ | More] -> (sk.refined? Name More))

\\ Identical helper identities and parameter positions give the same
\\ universally quantified statement, independently of binder spelling.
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

(define sk.rule
  Files [law _ Params Requirement Expectation] _ Refinements Context [returns Proof] ->
    (let Args (sk.arguments Params Refinements)
         Conclusion (sk.return-proposition Expectation Args)
         Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
      (sj.check-context Files (sk.return-allowed Premise Conclusion) Context
        (sk.return-goal Premise Conclusion) Proof))
  Files [law _ Params _ Expectation] _ Refinements _ [normalize] ->
    (sk.returned-true? (sk.eval-helper Files Expectation Params Refinements))
  _ [law _ _ none _] _ _ _ [vacuous] -> false
  Files [law _ Params Requirement _] _ Refinements _ [vacuous] ->
    (sk.definitely-not-true? (sk.eval-helper Files Requirement Params Refinements))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-integer Variable IntegerProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable integer] | Refinements] Context IntegerProof)
           (sk.rule Files [law Key Params Requirement Expectation] Checked
                    [[Variable noninteger] | Refinements] Context OtherProof)))
  \\ The third branch includes every non-nil, non-cons Term, including
  \\ integers, atoms, tuples, maps and runtime-only constructors. Fresh
  \\ head/tail names denote arbitrary Terms, including improper tails.
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [cases-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (and (sk.unrefined-variable? Variable Params Refinements)
      (and (sk.names? [Head Tail])
        (and (not (element? Head Params))
          (and (not (element? Tail Params))
            (and (not (sk.refined? Head Refinements))
              (and (not (sk.refined? Tail Refinements))
                (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                       [[Variable [value [ev-nil]]] | Refinements] Context NilProof)
                  (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                         [[Head bound] [Tail bound] [Variable [value [ev-cons [ev-var Head] [ev-var Tail]]]] | Refinements] Context ConsProof)
                       (sk.rule Files [law Key Params Requirement Expectation] Checked
                         [[Variable nonlist] | Refinements] Context OtherProof)))))))))
  Files [law Key Params Requirement Expectation] Checked Refinements Context
    [induct-list Variable Head Tail NilProof ConsProof OtherProof] ->
    (and (element? Variable Params)
      (and (sk.unrefined-variable? Variable Params Refinements)
        (and (sk.names? [Head Tail])
          (and (not (element? Head Params))
            (and (not (element? Tail Params))
              (and (not (sk.refined? Head Refinements))
                (and (not (sk.refined? Tail Refinements))
                  (let Args (sk.tail-args Params Variable Tail Refinements)
                       Conclusion (sk.return-proposition Expectation Args)
                       Premise (if (= Requirement none) none (sk.return-proposition Requirement Args))
                       IH (sk.return-goal Premise Conclusion)
                    (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                           [[Variable [value [ev-nil]]] | Refinements] Context NilProof)
                      (and (sk.rule Files [law Key Params Requirement Expectation] Checked
                             [[Head bound] [Tail bound] [Variable [value [ev-cons [ev-var Head] [ev-var Tail]]]] | Refinements]
                             [IH | Context] ConsProof)
                           (sk.rule Files [law Key Params Requirement Expectation] Checked
                             [[Variable nonlist] | Refinements] Context OtherProof)))))))))))
  _ Law Checked _ _ [use Module Name Arity] ->
    (sk.prior? [Module Name Arity] (sk.statement Law) Checked)
  _ _ _ _ _ _ -> false)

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
