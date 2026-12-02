\\ An independent intuitionistic judgment for return facts. It does not alter
\\ evaluation or let a certificate supply facts to the theorem checker.
\\ A return proposition means that the named call returns exactly Value;
\\ implication introduces its antecedent only in the nested proof.

(define sj.name?
  Name -> (and (string? Name) (not (= Name ""))))

(define sj.list?
  [] -> true
  [_ | More] -> (sj.list? More)
  _ -> false)

(define sj.proposition?
  [returns Module Name Args _] ->
    (and (string? Module) (and (string? Name) (sj.list? Args)))
  [forall Name Body] -> (and (string? Name) (sj.proposition? Body))
  [exists Name Body] -> (and (string? Name) (sj.proposition? Body))
  [exists-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [implies Antecedent Consequent] ->
    (and (sj.proposition? Antecedent) (sj.proposition? Consequent))
  _ -> false)

\\ Facts are collected only after their proofs check in the current context.
\\ The accumulator is internal to the judgment, never certificate input.
(define sj.derive
  Files Allowed Context Goal Proof ->
    (sj.derive-scoped Files Allowed [] Context [] Goal Proof))

(define sj.derive-scoped
  Files Allowed Refinements Context Facts Goal [with-aux [forall Name Body] Proof Next] ->
    (and (sj.valid-proposition? Files [forall Name Body] [])
      (and (sj.derive-scoped Files [validated-calls] [] [] [] [forall Name Body] Proof)
        (sj.derive-scoped Files Allowed Refinements [[forall Name Body] | Context] Facts Goal Next)))
  Files Allowed Refinements Context Facts [forall Name Body] [forall-intro Fresh Proof] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall Name Body]]))
        (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements] Context Facts
          (sj.substitute Name [ev-var Fresh] Body) Proof)))
  Files Allowed Refinements Context Facts Goal [forall-elim [forall Name Body] Value Proof] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (and (= Goal (sj.substitute Name Value Body))
          (sj.derive-scoped Files Allowed Refinements Context Facts [forall Name Body] Proof))))
  Files Allowed Refinements Context Facts [forall Name Body] [induct-list Head Tail Nil Cons Other] ->
    (and (and (sj.name? Head) (and (sj.name? Tail) (not (= Head Tail))))
      (and (not (sj.occurs? Name [Allowed Refinements Context Facts]))
      (and (not (sj.occurs? Head [Allowed Refinements Context Facts [forall Name Body]]))
        (and (not (sj.occurs? Tail [Allowed Refinements Context Facts [forall Name Body]]))
          (and (sj.capture-free? Name [ev-cons [ev-var Head] [ev-var Tail]] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-nil] Body) Nil)
              (and (sj.derive-scoped Files Allowed [[Head bound] [Tail bound] | Refinements]
                     [(sj.substitute Name [ev-var Tail] Body) | Context] Facts
                     (sj.substitute Name [ev-cons [ev-var Head] [ev-var Tail]] Body) Cons)
                   (sj.derive-scoped Files Allowed [[Name nonlist] | Refinements] Context Facts Body Other))))))))
  Files Allowed Refinements Context Facts Goal [with-integer Name Proof Next] ->
    (and (element? (sr.refinement Name Refinements) [bound nonlist])
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "is_integer" [[ev-var Name]] [ev-atom "true"]] Proof)
           (sj.derive-scoped Files Allowed [[Name integer] | Refinements]
             Context Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal [cases-integer Name Yes No] ->
    (and (element? (sr.refinement Name Refinements) [bound nonlist])
      (and (sj.derive-scoped Files Allowed [[Name integer] | Refinements] Context Facts Goal Yes)
           (sj.derive-scoped Files Allowed [[Name noninteger] | Refinements] Context Facts Goal No)))
  Files Allowed Refinements Context Facts [implies [returns Module Call Args [ev-atom "true"]] _] [vacuous] ->
    (and (sj.allowed-return? Files Module Call Args [ev-atom "true"] Allowed Refinements)
      (sr.definitely-not-true? (sr.eval-call-with-facts Files Module Call Args Refinements 1000 Facts)
        Refinements))
  Files Allowed Refinements Context Facts [implies Antecedent Consequent] [intro Proof] ->
    (sj.derive-scoped Files Allowed Refinements [Antecedent | Context] Facts Consequent Proof)
  Files Allowed Refinements Context Facts [exists Name Body] [exists-intro Value Proof] ->
    (and (sj.valid-value? Value (sj.refinement-names Refinements))
      (and (sj.capture-free? Name Value Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Value Body) Proof)))
  Files Allowed Refinements _ Facts [exists Name [returns Module Call Args [ev-var Name]]] [exists-evaluate] ->
    (and (not (sj.occurs? Name Args))
      (and (sj.allowed-call-checked? Files Module Call Args Allowed Refinements)
        (sj.success? (sr.eval-call-with-facts Files Module Call Args Refinements 1000 Facts))))
  Files Allowed Refinements Context Facts [exists-integer Name Body] [exists-integer-intro Value Proof] ->
    (and (sj.integer-witness? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Value Body) Proof)))
  Files Allowed Refinements _ Facts [exists-integer Name [returns Module Call Args [ev-var Name]]] [exists-integer-evaluate] ->
    (and (not (sj.occurs? Name Args))
      (and (sj.allowed-call-checked? Files Module Call Args Allowed Refinements)
        (sj.integer-success? (sr.eval-call-with-facts Files Module Call Args Refinements 1000 Facts) Refinements)))
  Files Allowed Refinements Context Facts Goal [exists-integer-elim [exists-integer Name Body] Fresh Proof Next] ->
    (and (string? Fresh)
      (and (sj.proposition? [exists-integer Name Body])
        (and (not (sj.occurs? Fresh [Goal Allowed Refinements Context Facts [exists-integer Name Body]]))
          (and (sj.derive-scoped Files Allowed Refinements Context Facts [exists-integer Name Body] Proof)
            (sj.derive-scoped Files Allowed [[Fresh integer] | Refinements]
              [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts Goal Next)))))
  Files Allowed Refinements Context Facts Goal [exists-elim [exists Name Body] Fresh Proof Next] ->
    (and (sj.name? Fresh)
      (and (sj.proposition? [exists Name Body])
        (and (not (sj.occurs? Fresh [Goal Allowed Refinements Context Facts [exists Name Body]]))
          (and (sj.derive-scoped Files Allowed Refinements Context Facts [exists Name Body] Proof)
            (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
              [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts Goal Next)))))
  _ _ _ Context _ Goal [hypothesis] -> (element? Goal Context)
  Files Allowed Refinements Context Facts Goal [apply Antecedent Function Argument] ->
    (and (sj.proposition? Antecedent)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts [implies Antecedent Goal] Function)
           (sj.derive-scoped Files Allowed Refinements Context Facts Antecedent Argument)))
  Files Allowed Refinements Context Facts Goal
    [andalso-part Side [returns Module Name Args [ev-atom "true"]] Proof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts
            [returns Module Name Args [ev-atom "true"]] Proof)
      (= Goal (sr.andalso-operand Files Module Name Args Side)))
  Files Allowed Refinements Context Facts Goal [with-fact Fact Proof Body] ->
    (and (sj.return? Fact)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts Fact Proof)
           (sj.derive-scoped Files Allowed Refinements Context [Fact | Facts] Goal Body)))
  Files Allowed Refinements Context Facts Goal [evaluate-with Fact Proof] ->
    (sj.derive-scoped Files Allowed Refinements Context Facts Goal
      [with-fact Fact Proof [evaluate]])
  Files _ Refinements _ Facts [returns Module Name Args Value] [evaluate-known] ->
    (and (sj.known-call? Files Module Name Args)
      (and (sj.valid-values-in-scope? Args Refinements)
        (and (sj.valid-value-in-scope? Value Refinements)
          (= (sr.eval-call-with-facts Files Module Name Args Refinements 1000 Facts) [ok Value]))))
  Files Allowed Refinements _ Facts [returns Module Name Args Value] [evaluate] ->
    (and (sj.allowed-return? Files Module Name Args Value Allowed Refinements)
      (= (sr.eval-call-with-facts Files Module Name Args Refinements 1000 Facts) [ok Value]))
  _ _ _ _ _ _ _ -> false)

\\ Auxiliary propositions are closed and refer only to known, validated calls.
(define sj.refinement-names
  [] -> []
  [[Name _] | More] -> [Name | (sj.refinement-names More)]
  [_ | More] -> (sj.refinement-names More))

(define sj.valid-value?
  [ev-var Name] Scope -> (element? Name Scope)
  [ev-int Digits] _ -> (and (string? Digits) (and (sr.decimal? Digits) (= Digits (sr.canonical-int Digits))))
  [ev-atom Name] _ -> (string? Name)
  [ev-nil] _ -> true
  [ev-cons Head Tail] Scope -> (and (sj.valid-value? Head Scope) (sj.valid-value? Tail Scope))
  _ _ -> false)

(define sj.valid-value-in-scope?
  [ev-add Left Right] Refinements ->
    (and (sj.integer-witness? [ev-add Left Right] Refinements)
      (and (sj.valid-value-in-scope? Left Refinements) (sj.valid-value-in-scope? Right Refinements)))
  [ev-cons Head Tail] Refinements ->
    (and (sj.valid-value-in-scope? Head Refinements) (sj.valid-value-in-scope? Tail Refinements))
  Value Refinements -> (sj.valid-value? Value (sj.refinement-names Refinements)))

(define sj.valid-values-in-scope?
  [] _ -> true
  [Value | More] Refinements ->
    (and (sj.valid-value-in-scope? Value Refinements) (sj.valid-values-in-scope? More Refinements))
  _ _ -> false)

(define sj.valid-values?
  [] _ -> true
  [Value | More] Scope -> (and (sj.valid-value? Value Scope) (sj.valid-values? More Scope))
  _ _ -> false)

(define sj.known-call?
  Files Module Name Args ->
    (and (string? Module) (and (string? Name)
      (and (sj.list? Args)
        (or (sr.runtime-builtin? Module Name (length Args))
            (sr.has-def? Files Module Name (length Args)))))))

(define sj.valid-proposition?
  Files [returns Module Name Args Value] Scope ->
    (and (sj.known-call? Files Module Name Args)
      (and (sj.valid-values? Args Scope) (sj.valid-value? Value Scope)))
  Files [implies A B] Scope ->
    (and (sj.valid-proposition? Files A Scope) (sj.valid-proposition? Files B Scope))
  Files [forall Name Body] Scope ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition? Files Body [Name | Scope])))
  Files [exists Name Body] Scope ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition? Files Body [Name | Scope])))
  Files [exists-integer Name Body] Scope ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition? Files Body [Name | Scope])))
  _ _ _ -> false)

(define sj.allowed-call-checked?
  Files Module Name Args Allowed Refinements ->
    (or (sj.allowed-call? Module Name Args Allowed)
      (and (element? validated-calls Allowed)
        (and (sj.known-call? Files Module Name Args)
          (sj.valid-values-in-scope? Args Refinements)))))

(define sj.allowed-return?
  Files Module Name Args Value Allowed Refinements ->
    (or (element? [returns Module Name Args Value] Allowed)
      (and (element? validated-calls Allowed)
        (and (sj.known-call? Files Module Name Args)
          (and (sj.valid-values-in-scope? Args Refinements)
               (sj.valid-value-in-scope? Value Refinements))))))

(define sj.allowed-call?
  Module Name Args [[returns Module Name Args _] | _] -> true
  Module Name Args [_ | More] -> (sj.allowed-call? Module Name Args More)
  _ _ _ [] -> false)

(define sj.success?
  [ok _] -> true
  _ -> false)

(define sj.integer-witness?
  [ev-int Digits] _ ->
    (and (string? Digits)
      (and (sr.decimal? Digits) (= Digits (sr.canonical-int Digits))))
  [ev-var Name] Refinements -> (= (sr.refinement Name Refinements) integer)
  [ev-add Left Right] Refinements ->
    (and (sj.integer-witness? Left Refinements) (sj.integer-witness? Right Refinements))
  _ _ -> false)

(define sj.integer-success?
  [ok Value] Refinements -> (sj.integer-witness? Value Refinements)
  _ _ -> false)

(define sj.capture-free?
  Name _ [forall Name _] -> true
  Name Value [forall Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [exists-integer Name _] -> true
  Name Value [exists-integer Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [exists Name _] -> true
  Name Value [exists Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name Value [First | Rest] ->
    (and (sj.capture-free? Name Value First) (sj.capture-free? Name Value Rest))
  _ _ _ -> true)

\\ Replace free symbolic values, respecting existential binders.
(define sj.substitute
  Name Value [ev-var Name] -> Value
  Name _ [forall Name Body] -> [forall Name Body]
  Name Value [forall Binder Body] -> [forall Binder (sj.substitute Name Value Body)]
  Name _ [exists-integer Name Body] -> [exists-integer Name Body]
  Name Value [exists-integer Binder Body] ->
    [exists-integer Binder (sj.substitute Name Value Body)]
  Name _ [exists Name Body] -> [exists Name Body]
  Name Value [exists Binder Body] ->
    [exists Binder (sj.substitute Name Value Body)]
  Name Value [First | Rest] ->
    [(sj.substitute Name Value First) | (sj.substitute Name Value Rest)]
  _ _ Other -> Other)

(define sj.occurs?
  Name Name -> true
  Name [ev-var Name] -> true
  Name [forall Name _] -> true
  Name [exists Name _] -> true
  Name [exists-integer Name _] -> true
  Name [First | Rest] -> (or (sj.occurs? Name First) (sj.occurs? Name Rest))
  _ _ -> false)

(define sj.return?
  [returns Module Name Args _] ->
    (and (string? Module) (and (string? Name) (sj.list? Args)))
  _ -> false)

\\ The empty context is essential: callers cannot inject an unproved fact.
(define sj.check
  Files Allowed Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed [] Goal Proof)))

\\ Only the kernel constructs this context, from structural induction.
(define sj.check-context
  Files Allowed Refinements Context Goal Proof ->
    (and (sj.proposition? Goal)
      (sj.derive-scoped Files Allowed Refinements Context [] Goal Proof)))
