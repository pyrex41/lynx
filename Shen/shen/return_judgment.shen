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
  [forall-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [forall-nonnegative-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [forall-nonpositive-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [and Left Right] -> (and (sj.proposition? Left) (sj.proposition? Right))
  [exists Name Body] -> (and (string? Name) (sj.proposition? Body))
  [exists-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [exists-nonnegative-integer Name Body] -> (and (string? Name) (sj.proposition? Body))
  [implies Antecedent Consequent] ->
    (and (sj.proposition? Antecedent) (sj.proposition? Consequent))
  _ -> false)

\\ Facts are collected only after their proofs check in the current context.
\\ The accumulator is internal to the judgment, never certificate input.
(define sj.derive
  Files Allowed Context Goal Proof ->
    (sj.derive-scoped Files Allowed [] Context [] Goal Proof))

(define sj.eval-context
  Refinements Context ->
    (if (sr.apply-dispatch? Context) [[apply-dispatch] | Refinements] Refinements))

(define sj.derive-scoped
  \\ Determinism is restricted to this source-validated, non-dispatching
  \\ initializer. In particular this rule never equates callback returns.
  Files Allowed Refinements Context Facts Goal
    [exists-init4-equal [exists Name Body] Fresh Value Args Proposition
      ExistsProof ValueProof WitnessProof Next] ->
    (and (sj.name? Fresh)
      (and (sj.list? Args)
        (and (= (length Args) 4)
          (and (sj.proposition? [exists Name Body])
            (and (sj.proposition? Proposition)
              (and (not (sj.occurs? Fresh [Files Allowed Refinements Context Facts Goal Value Args [exists Name Body]]))
                (and (sj.valid-value-in-scope? Value Refinements)
                  (and (sj.capture-free? Fresh Value Proposition)
                    (and (= Goal (sj.substitute Fresh Value Proposition))
                      (and (st.pure-closure! Files "Erlang.rand" "shuffle_init_bitstream" 4 [] false)
                        (and (sj.derive-scoped Files Allowed Refinements Context Facts
                               [exists Name Body] ExistsProof)
                          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                                 [returns "Erlang.rand" "shuffle_init_bitstream" Args Value] ValueProof)
                            (and (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
                                   [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts
                                   [returns "Erlang.rand" "shuffle_init_bitstream" Args [ev-var Fresh]] WitnessProof)
                                 (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
                                   [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts
                                   Proposition Next))))))))))))))
  \\ Every successful branch must end in the same exact local tail call.
  \\ Its remaining arguments are witnesses, not assumptions or evaluator
  \\ facts; only the checked first argument is fixed by the conclusion.
  Files Allowed Refinements Context Facts
    [exists X [exists Y [exists Z
      [returns TargetModule TargetName [First [ev-var X] [ev-var Y] [ev-var Z]] Value]]]]
    [required-tail-branches [returns Module Name Args Value] Proof] ->
    (and (sj.name? X)
      (and (sj.name? Y)
        (and (sj.name? Z)
          (and (sr.unique? [X Y Z])
            (and (not (sj.occurs? X [Allowed Refinements Context Facts Module Name Args Value First]))
              (and (not (sj.occurs? Y [Allowed Refinements Context Facts Module Name Args Value First]))
                (and (not (sj.occurs? Z [Allowed Refinements Context Facts Module Name Args Value First]))
                  (and (sj.allowed-return? Files TargetModule TargetName
                         [First [ev-var X] [ev-var Y] [ev-var Z]] Value
                         Allowed [[X bound] [Y bound] [Z bound] | Refinements])
                    (and (sj.derive-scoped Files Allowed Refinements Context Facts
                           [returns Module Name Args Value] Proof)
                      (sj.tail-branches-call? Files Module Name Args
                        TargetModule TargetName First 64))))))))))
  \\ A successful second call may force the bound first result to be a pair.
  \\ The definition's complete top-level match is checked below; no handler
  \\ identity or return-depth bound is supplied by the certificate.
  Files Allowed Refinements Context Facts
    [exists Left [exists Right [exists Result [and
      [returns M1 N1 A1 [ev-tuple [[ev-var Left] [ev-var Right]]]]
      [returns M2 N2 A2 [ev-var Result]]]]]]
    [required-bind-pair Fresh Index [returns Module Name Args Value] Proof] ->
    (let Pair [ev-tuple [[ev-var Left] [ev-var Right]]]
         Scope [[Left bound] [Right bound] [Result bound] | Refinements]
      (and (sj.name? Fresh)
        (and (sj.name? Left)
          (and (sj.name? Right)
            (and (sj.name? Result)
              (and (not (= Left Right))
                (and (not (element? Result [Left Right]))
                  (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts Module Name Args Value A1 A2]))
                    (and (not (sj.occurs? Left [Allowed Refinements Context Facts Module Name Args Value A1]))
                      (and (not (sj.occurs? Right [Allowed Refinements Context Facts Module Name Args Value A1]))
                        (and (not (sj.occurs? Result [Allowed Refinements Context Facts Module Name Args Value A1 A2]))
                          (and (sj.allowed-return? Files M1 N1 A1 Pair Allowed Scope)
                            (and (sj.allowed-return? Files M2 N2 A2 [ev-var Result] Allowed Scope)
                              (and (sj.derive-scoped Files Allowed Refinements Context Facts
                                     [returns Module Name Args Value] Proof)
                                (and (sj.success-requires-pair? Files M2 N2 A2 Index Pair)
                                  (sj.required-bind-call? Files Module Name Args M1 N1 A1 M2 N2
                                    (sj.replace-exact Pair [ev-var Fresh] A2) Fresh 64))))))))))))))))
  \\ Both calls are forced by a strict single-result bind. The second call's
  \\ arguments are checked with precisely that bound first result.
  Files Allowed Refinements Context Facts
    [exists State [exists Result [and
      [returns M1 N1 A1 [ev-var State]]
      [returns M2 N2 A2 [ev-var Result]]]]]
    [required-bind [returns Module Name Args Value] Proof] ->
    (and (sj.name? State)
      (and (sj.name? Result)
        (and (not (= State Result))
          (and (not (sj.occurs? State [Allowed Refinements Context Facts Module Name Args Value A1]))
            (and (not (sj.occurs? Result [Allowed Refinements Context Facts Module Name Args Value A1 A2]))
              (and (sj.allowed-return? Files M1 N1 A1 [ev-var State]
                     Allowed [[State bound] [Result bound] | Refinements])
                (and (sj.allowed-return? Files M2 N2 A2 [ev-var Result]
                       Allowed [[State bound] [Result bound] | Refinements])
                  (and (sj.derive-scoped Files Allowed Refinements Context Facts
                         [returns Module Name Args Value] Proof)
                    (sj.required-bind-call? Files Module Name Args M1 N1 A1 M2 N2 A2 State 64)))))))))
  \\ A successful call entails a successful call at a mandatory evaluation
  \\ prefix. Search fuel bounds only this syntactic check, not return depth.
  Files Allowed Refinements Context Facts
    [exists Witness [returns TargetModule TargetName TargetArgs [ev-var Witness]]]
    [required-call [returns Module Name Args Value] Proof] ->
    (and (sj.name? Witness)
      (and (not (sj.occurs? Witness [Allowed Refinements Context Facts Module Name Args Value TargetArgs]))
        (and (sj.allowed-return? Files TargetModule TargetName TargetArgs [ev-var Witness]
               Allowed [[Witness bound] | Refinements])
          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                 [returns Module Name Args Value] Proof)
            (sj.required-call? Files Module Name Args TargetModule TargetName TargetArgs 64)))))
  \\ Unlike with-aux, this lemma may mention current parameters and depend on
  \\ current hypotheses. It is checked in precisely that context and is never
  \\ exported out of the continuation.
  Files Allowed Refinements Context Facts Goal [with-scoped-aux Proposition Proof Next] ->
    (and (sj.valid-proposition-typed? Files Proposition
           (sj.refinement-names Refinements)
           (sj.refinement-integers (sj.refinement-names Refinements) Refinements))
      (and (sj.derive-scoped Files Allowed Refinements Context Facts Proposition Proof)
           (sj.derive-scoped Files Allowed Refinements [Proposition | Context] Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal [with-aux [forall Name Body] Proof Next] ->
    (and (sj.valid-proposition? Files [forall Name Body] [])
      (and (sj.derive-scoped Files [validated-calls] [] [] [] [forall Name Body] Proof)
        (sj.derive-scoped Files Allowed Refinements [[forall Name Body] | Context] Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal
    [with-aux [forall-integer Name Body] Proof Next] ->
    (and (sj.valid-proposition? Files [forall-integer Name Body] [])
      (and (sj.derive-scoped Files [validated-calls] [] [] [] [forall-integer Name Body] Proof)
        (sj.derive-scoped Files Allowed Refinements [[forall-integer Name Body] | Context] Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal
    [with-aux [forall-nonnegative-integer Name Body] Proof Next] ->
    (and (sj.valid-proposition? Files [forall-nonnegative-integer Name Body] [])
      (and (sj.derive-scoped Files [validated-calls] [] [] [] [forall-nonnegative-integer Name Body] Proof)
        (sj.derive-scoped Files Allowed Refinements
          [[forall-nonnegative-integer Name Body] | Context] Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal
    [with-aux [forall-nonpositive-integer Name Body] Proof Next] ->
    (and (sj.valid-proposition? Files [forall-nonpositive-integer Name Body] [])
      (and (sj.derive-scoped Files [validated-calls] [] [] [] [forall-nonpositive-integer Name Body] Proof)
        (sj.derive-scoped Files Allowed Refinements
          [[forall-nonpositive-integer Name Body] | Context] Facts Goal Next)))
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
  Files Allowed Refinements Context Facts [forall-integer Name Body] [forall-integer-intro Fresh Proof] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-integer Name Body]]))
        (sj.derive-scoped Files Allowed [[Fresh integer] | Refinements] Context Facts
          (sj.substitute Name [ev-var Fresh] Body) Proof)))
  Files Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]
    [forall-nonnegative-integer-intro Fresh Proof] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
        (sj.derive-scoped Files Allowed
          [[integer-bound Fresh "0" at-least] [Fresh integer] | Refinements] Context Facts
          (sj.substitute Name [ev-var Fresh] Body) Proof)))
  Files Allowed Refinements Context Facts Goal [forall-integer-elim [forall-integer Name Body] Value Proof] ->
    (and (sj.integer-witness? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (and (= Goal (sj.substitute Name Value Body))
          (sj.derive-scoped Files Allowed Refinements Context Facts [forall-integer Name Body] Proof))))
  Files Allowed Refinements Context Facts Goal
    [forall-nonnegative-integer-elim [forall-nonnegative-integer Name Body] Value [hypothesis]] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonnegative-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (and (= Goal (sj.substitute Name Value Body))
            (or (element? [forall-nonnegative-integer Name Body] Context)
              (sj.induction-hypothesis-index? Name Body Value Refinements Context))))))
  Files Allowed Refinements Context Facts Goal
    [forall-nonnegative-integer-elim [forall-nonnegative-integer Name Body] Value Proof] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonnegative-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (and (= Goal (sj.substitute Name Value Body))
            (sj.derive-scoped Files Allowed Refinements Context Facts
              [forall-nonnegative-integer Name Body] Proof)))))
  Files Allowed Refinements Context Facts Goal
    [forall-nonpositive-integer-elim [forall-nonpositive-integer Name Body] Value [hypothesis]] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonpositive-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (and (= Goal (sj.substitute Name Value Body))
            (or (element? [forall-nonpositive-integer Name Body] Context)
              (sj.negative-induction-hypothesis-index? Name Body Value Refinements Context))))))
  Files Allowed Refinements Context Facts Goal
    [forall-elim-many Proposition Values Proof] ->
    (and (sj.proposition? Proposition)
      (and (sj.list? Values)
        (and (sj.derive-scoped Files Allowed Refinements Context Facts Proposition Proof)
          (sj.eliminate-universals? Proposition Values Refinements Goal))))
  Files Allowed Refinements Context Facts Goal
    [forall-nonnegative-integer-elim [forall-nonnegative-integer Name Body] Value Proof] ->
    (and (sj.nonnegative-integer-witness? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (and (= Goal (sj.substitute Name Value Body))
          (sj.derive-scoped Files Allowed Refinements Context Facts
            [forall-nonnegative-integer Name Body] Proof))))
  Files Allowed Refinements Context Facts Goal
    [forall-nonpositive-integer-elim [forall-nonpositive-integer Name Body] Value Proof] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonpositive-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (and (= Goal (sj.substitute Name Value Body))
            (sj.derive-scoped Files Allowed Refinements Context Facts
              [forall-nonpositive-integer Name Body] Proof)))))
  Files Allowed Refinements Context Facts
    [forall-nonnegative-integer Name Body] [forall-nonnegative-integer-intro Fresh Proof] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
        (and (sj.capture-free? Name [ev-var Fresh] Body)
          (sj.derive-scoped Files Allowed [[integer-bound Fresh "0" at-least] [Fresh integer] | Refinements]
            Context Facts (sj.substitute Name [ev-var Fresh] Body) Proof))))
  Files Allowed Refinements Context Facts
    [forall-nonpositive-integer Name Body] [forall-nonpositive-integer-intro Fresh Proof] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonpositive-integer Name Body]]))
        (and (sj.capture-free? Name [ev-var Fresh] Body)
          (sj.derive-scoped Files Allowed [[integer-bound Fresh "1" below] [Fresh integer] | Refinements]
            Context Facts (sj.substitute Name [ev-var Fresh] Body) Proof))))
  Files Allowed Refinements Context Facts
    [forall-nonpositive-integer Name Body] [induct-nonpositive-integer Fresh Base Step] ->
    (and (sj.valid-proposition? Files [forall-nonpositive-integer Name Body] [])
      (and (sj.name? Fresh)
        (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonpositive-integer Name Body]]))
          (and (sj.capture-free? Name [ev-int "0"] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-int "0"] Body) Base)
              (and (sj.capture-free? Name [ev-var Fresh] Body)
                (sj.derive-scoped Files Allowed
                  [[integer-bound Fresh "0" below] [Fresh integer] | Refinements]
                  [[negative-induction-hypothesis Fresh Name Body] | Context] Facts
                  (sj.substitute Name [ev-var Fresh] Body) Step)))))))
  Files Allowed Refinements Context Facts
    [forall-nonnegative-integer Name Body] [induct-nonnegative-integer Fresh Base Step] ->
    (and (sj.valid-proposition? Files [forall-nonnegative-integer Name Body] [])
      (and (sj.name? Fresh)
        (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
          (and (sj.capture-free? Name [ev-int "0"] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-int "0"] Body) Base)
              (and (sj.capture-free? Name [ev-var Fresh] Body)
                (sj.derive-scoped Files Allowed
                  [[integer-bound Fresh "1" at-least] [Fresh integer] | Refinements]
                  [[induction-hypothesis Fresh Name Body] | Context] Facts
                   (sj.substitute Name [ev-var Fresh] Body) Step)))))))
  Files Allowed Refinements Context Facts
    [forall-nonnegative-integer Name Body] [induct-nonnegative-integer-strong Fresh Base Step] ->
    \\ Parameters already in scope remain fixed throughout the induction.
    (and (sj.valid-proposition-typed? Files [forall-nonnegative-integer Name Body]
           (sj.refinement-names Refinements)
           (sj.refinement-integers (sj.refinement-names Refinements) Refinements))
      (and (sj.name? Fresh)
        (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
          (and (sj.capture-free? Name [ev-int "0"] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-int "0"] Body) Base)
              (and (sj.capture-free? Name [ev-var Fresh] Body)
                (sj.derive-scoped Files Allowed
                  [[integer-bound Fresh "1" at-least] [Fresh integer] | Refinements]
                  [[strong-induction-hypothesis Fresh Name Body] | Context] Facts
                  (sj.substitute Name [ev-var Fresh] Body) Step)))))))
  Files Allowed Refinements Context Facts
    [forall-nonnegative-integer Name Body]
    [induct-nonnegative-integer-from-two Fresh Zero One Step] ->
    (and (sj.valid-proposition? Files [forall-nonnegative-integer Name Body] [])
      (and (sj.name? Fresh)
        (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
          (and (sj.capture-free? Name [ev-int "0"] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-int "0"] Body) Zero)
              (and (sj.capture-free? Name [ev-int "1"] Body)
                (and (sj.derive-scoped Files Allowed Refinements Context Facts
                       (sj.substitute Name [ev-int "1"] Body) One)
                  (and (sj.capture-free? Name [ev-var Fresh] Body)
                    (sj.derive-scoped Files Allowed
                      [[integer-bound Fresh "2" at-least] [Fresh integer] | Refinements]
                       [[induction-hypothesis Fresh Name Body] | Context] Facts
                       (sj.substitute Name [ev-var Fresh] Body) Step)))))))))
  Files Allowed Refinements Context Facts
    [forall-nonnegative-integer Name Body]
    [induct-nonnegative-integer-from-two-strong Fresh Zero One Step] ->
    (and (sj.valid-proposition? Files [forall-nonnegative-integer Name Body] [])
      (and (sj.name? Fresh)
        (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts [forall-nonnegative-integer Name Body]]))
          (and (sj.capture-free? Name [ev-int "0"] Body)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   (sj.substitute Name [ev-int "0"] Body) Zero)
              (and (sj.capture-free? Name [ev-int "1"] Body)
                (and (sj.derive-scoped Files Allowed Refinements Context Facts
                       (sj.substitute Name [ev-int "1"] Body) One)
                  (and (sj.capture-free? Name [ev-var Fresh] Body)
                    (sj.derive-scoped Files Allowed
                      [[integer-bound Fresh "2" at-least] [Fresh integer] | Refinements]
                      [[strong-induction-hypothesis Fresh Name Body] | Context] Facts
                      (sj.substitute Name [ev-var Fresh] Body) Step)))))))))
  Files Allowed Refinements Context Facts Goal [use-induction-hypothesis [ev-add [ev-var Fresh] [ev-int Negative]]] ->
    (or (sj.induction-hypothesis? Fresh Negative Goal Refinements Context)
        (sj.negative-induction-hypothesis? Fresh Negative Goal Refinements Context))
  \\ Reify a two-list measure only from exact checked length returns and a
  \\ checked addition return.  The hypothesis remains the same motive at the
  \\ strictly smaller index; no return from either worker is postulated.
  Files Allowed Refinements Context Facts Goal
    [use-combined-measure Left Right LeftSize RightSize Fresh Negative
      LeftProof RightProof SumProof] ->
    (and (sj.valid-values-in-scope? [Left Right LeftSize RightSize] Refinements)
      (and (sj.integer-witness? LeftSize Refinements)
        (and (sj.integer-witness? RightSize Refinements)
          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                 [returns "Erlang.erlang" "length" [Left] LeftSize] LeftProof)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   [returns "Erlang.erlang" "length" [Right] RightSize] RightProof)
              (and (sj.derive-scoped Files Allowed Refinements Context Facts
                     [returns "Erlang.erlang" "+" [LeftSize RightSize]
                       [ev-add [ev-var Fresh] [ev-int Negative]]] SumProof)
                   (sj.combined-induction-hypothesis?
                     Fresh Negative [ev-add LeftSize RightSize] Goal Refinements Context)))))))
  Files Allowed Refinements Context Facts Goal
    [use-strong-induction-hypothesis [ev-add [ev-var Fresh] [ev-int Negative]]] ->
    (sj.strong-induction-hypothesis? Fresh Negative Goal Refinements Context)
  \\ Well-founded induction on the sum of two strictly positive integers.
  \\ Each admitted recursive instance subtracts the smaller from the larger,
  \\ preserving positivity and strictly decreasing the natural-number sum.
  Files Allowed Refinements Context Facts
    [forall-integer A [forall-integer B
      [implies [returns "Erlang.erlang" ">" [[ev-var A] [ev-int "0"]] [ev-atom "true"]]
       [implies [returns "Erlang.erlang" ">" [[ev-var B] [ev-int "0"]] [ev-atom "true"]] Body]]]]
    [induct-positive-pair X Y Proof] ->
    (and (sj.name? A) (and (sj.name? B) (and (not (= A B))
      (and (sj.name? X) (and (sj.name? Y) (and (not (= X Y))
        (and (not (element? X [A B])) (and (not (element? Y [A B]))
        (and (not (sj.occurs? X [Allowed Refinements Context Facts Body]))
          (and (not (sj.occurs? Y [Allowed Refinements Context Facts Body]))
            (and (sj.capture-free? A [ev-var X] Body)
              (and (sj.capture-free? B [ev-var Y] Body)
                (sj.derive-scoped Files Allowed
                  [[integer-bound X "1" at-least] [X integer]
                   [integer-bound Y "1" at-least] [Y integer] | Refinements]
                  [[positive-pair-hypothesis X Y A B Body] | Context] Facts
                  (sj.substitute B [ev-var Y] (sj.substitute A [ev-var X] Body))
                  Proof)))))))))))))
  Files _ Refinements Context _ Goal [use-positive-pair-induction Left Right] ->
    (sj.positive-pair-induction? Left Right Goal Refinements Context)
  Files Allowed Refinements Context Facts Goal
    [cases-integer-order Left Right Below Equal Above] ->
    (and (sj.name? Left) (and (sj.name? Right) (and (not (= Left Right))
      (and (sj.integer-witness? [ev-var Left] Refinements)
        (and (sj.integer-witness? [ev-var Right] Refinements)
          (and (sj.derive-scoped Files Allowed [[integer-relation Left Right below] | Refinements]
                 Context Facts Goal Below)
            (and (sj.derive-scoped Files Allowed [[integer-relation Left Right equal] | Refinements]
                   Context Facts Goal Equal)
                 (sj.derive-scoped Files Allowed [[integer-relation Right Left below] | Refinements]
                   Context Facts Goal Above))))))))
  Files Allowed Refinements Context Facts Goal
    [cases-integer-expression-relation Left Right Below AtLeast] ->
    (and (sj.valid-value-in-scope? Left Refinements)
      (and (sj.valid-value-in-scope? Right Refinements)
        (and (sj.integer-witness? Left Refinements)
          (and (sj.integer-witness? Right Refinements)
            (let L (sj.normalize-value Left Refinements)
              (let R (sj.normalize-value Right Refinements)
                (and (not (sj.occurs? invalid-integer-expression [L R]))
                  (and (not (= L R))
                    (and (sj.derive-scoped Files Allowed
                           [[integer-expression-relation L R below] | Refinements] Context Facts Goal Below)
                         (sj.derive-scoped Files Allowed
                           [[integer-expression-relation L R at-least] | Refinements] Context Facts Goal AtLeast))))))))))
  Files Allowed Refinements Context Facts Goal
    [cases-integer-relation Left Right Below AtLeast] ->
    (and (sj.name? Left)
      (and (sj.name? Right)
        (and (not (= Left Right))
          (and (sj.integer-witness? [ev-var Left] Refinements)
            (and (sj.integer-witness? [ev-var Right] Refinements)
              (and (sj.derive-scoped Files Allowed [[integer-relation Left Right below] | Refinements]
                     Context Facts Goal Below)
                   (sj.derive-scoped Files Allowed [[integer-relation Left Right at-least] | Refinements]
                     Context Facts Goal AtLeast)))))))
  Files Allowed Refinements Context Facts Goal
    [cases-integer-parity Variable Even Odd] ->
    (and (sj.integer-witness? [ev-var Variable] Refinements)
      (and (= (sn.integer-parity Variable Refinements) unknown)
        (and (sj.derive-scoped Files Allowed
                   [[integer-parity Variable "0"] | Refinements] Context Facts Goal Even)
             (sj.derive-scoped Files Allowed
                   [[integer-parity Variable "1"] | Refinements] Context Facts Goal Odd))))
  Files Allowed Refinements Context Facts Goal
    [cases-integer-bound Variable Bound BelowProof AtLeastProof] ->
    (and (sj.integer-witness? [ev-var Variable] Refinements)
      (and (string? Bound)
        (and (sr.decimal? Bound)
          (let Cut (sr.canonical-int Bound)
            (and (= Bound Cut)
              (and (= (sn.integer-cut Variable Cut Refinements) unknown)
                (and (sj.derive-scoped Files Allowed [[integer-bound Variable Cut below] | Refinements]
                       Context Facts Goal BelowProof)
                     (sj.derive-scoped Files Allowed [[integer-bound Variable Cut at-least] | Refinements]
                       Context Facts Goal AtLeastProof))))))))
  \\ A finite byte lemma is checked for every value, not sampled.  The seal
  \\ prevents a witness produced in one lexical scope being replayed in another.
  \\ Each instance is checked closed, without importing assumptions or facts.
  Files Allowed Refinements Context Facts Goal
    [enumerate-byte Variable [scope Allowed Refinements Context Facts Goal]] ->
    (and (sj.integer-witness? [ev-var Variable] Refinements)
      (and (= (sn.integer-cut Variable "0" Refinements) at-least)
        (and (= (sn.integer-cut Variable "256" Refinements) below)
          (sj.enumerate-byte Files Variable Goal 0))))
  \\ Exhaustive split of an arbitrary in-scope term.  The two fresh fields
  \\ stand for the components only in the pair branch; replacing the free
  \\ variable throughout that branch is substitution of equals, not a new
  \\ return fact.  The other branch retains the original term and must prove
  \\ the same goal under the explicit non-pair refinement.
  Files Allowed Refinements Context Facts Goal [cases-pair Variable Left Right Pair Other] ->
    (and (= (sr.refinement Variable Refinements) bound)
      (and (sj.name? Left)
        (and (sj.name? Right)
          (and (not (= Left Right))
            (and (not (sj.occurs? Left [Allowed Refinements Context Facts Goal]))
              (and (not (sj.occurs? Right [Allowed Refinements Context Facts Goal]))
                (let Value [ev-tuple [[ev-var Left] [ev-var Right]]]
                  (and (sj.derive-scoped Files (sj.substitute Variable Value Allowed)
                         [[Left bound] [Right bound] | Refinements]
                         (sj.substitute Variable Value Context)
                         (sj.substitute Variable Value Facts)
                         (sj.substitute Variable Value Goal) Pair)
                    (sj.derive-scoped Files Allowed
                       [[Variable [not-tuple-arity 2]] | Refinements]
                       Context Facts Goal Other)))))))))
  Files Allowed Refinements Context Facts Goal [cases-list Variable Head Tail Nil Cons Other] ->
    (and (= (sr.refinement Variable Refinements) bound)
      (and (sj.name? Head)
        (and (sj.name? Tail)
          (and (not (= Head Tail))
            (and (not (sj.occurs? Head [Allowed Refinements Context Facts Goal]))
              (and (not (sj.occurs? Tail [Allowed Refinements Context Facts Goal]))
                (let Empty [ev-nil]
                     Pair [ev-cons [ev-var Head] [ev-var Tail]]
                  (and (sj.derive-scoped Files (sj.substitute Variable Empty Allowed)
                         Refinements (sj.substitute Variable Empty Context)
                         (sj.substitute Variable Empty Facts)
                         (sj.substitute Variable Empty Goal) Nil)
                    (and (sj.derive-scoped Files (sj.substitute Variable Pair Allowed)
                           [[Head bound] [Tail bound] | Refinements]
                           (sj.substitute Variable Pair Context)
                           (sj.substitute Variable Pair Facts)
                           (sj.substitute Variable Pair Goal) Cons)
                      (sj.derive-scoped Files Allowed [[Variable nonlist] | Refinements]
                        Context Facts Goal Other))))))))))
  Files Allowed Refinements Context Facts [and Left Right] [and-intro LeftProof RightProof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts Left LeftProof)
         (sj.derive-scoped Files Allowed Refinements Context Facts Right RightProof))
  Files Allowed Refinements Context Facts Goal [and-elim Left Right Proof Next] ->
    (and (sj.proposition? Left)
      (and (sj.proposition? Right)
        (and (sj.derive-scoped Files Allowed Refinements Context Facts [and Left Right] Proof)
          (sj.derive-scoped Files Allowed Refinements [Left Right | Context] Facts Goal Next))))
  Files Allowed Refinements Context Facts Goal [and-left Right Proof] ->
    (and (sj.proposition? Right)
      (sj.derive-scoped Files Allowed Refinements Context Facts [and Goal Right] Proof))
  Files Allowed Refinements Context Facts Goal [and-right Left Proof] ->
    (and (sj.proposition? Left)
      (sj.derive-scoped Files Allowed Refinements Context Facts [and Left Goal] Proof))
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
  Files Allowed Refinements Context Facts [forall Name Body]
    [induct-binary Tail Empty Step Other] ->
    (and (sj.name? Tail)
      (and (not (sj.occurs? Name [Allowed Refinements Context Facts]))
        (and (not (sj.occurs? Tail [Allowed Refinements Context Facts [forall Name Body]]))
          (and (sj.binary-branch Files Allowed Refinements Context Facts Name Body
                 [ev-bitstring [] "0"] Empty)
            (and (sj.induct-binary-byte Files Allowed [[Tail binary] | Refinements]
                   [(sj.substitute Name [ev-var Tail] Body) | Context] Facts Name Body Tail Step 0)
                 (sj.derive-scoped Files Allowed [[Name nonbinary] | Refinements]
                   Context Facts Body Other))))))
  Files Allowed Refinements Context Facts Goal [with-integer Name Proof Next] ->
    (and (element? (sr.refinement Name Refinements) [bound nonlist])
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "is_integer" [[ev-var Name]] [ev-atom "true"]] Proof)
            (sj.derive-scoped Files Allowed [[Name integer] | Refinements]
               Context Facts Goal Next)))
  Files Allowed Refinements Context Facts Goal [with-binary Name Proof Next] ->
    (and (element? (sr.refinement Name Refinements) [bound nonlist])
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "is_binary" [[ev-var Name]] [ev-atom "true"]] Proof)
           (sj.derive-scoped Files Allowed [[Name binary] | Refinements]
             Context Facts Goal Next)))
  \\ A successful Erlang length is always a nonnegative integer. The checked
  \\ return fact, not the certificate, supplies the refinement.
  Files Allowed Refinements Context Facts Goal [with-length-result List Name Proof Next] ->
    (and (sj.valid-value-in-scope? List Refinements)
      (and (= (sr.refinement Name Refinements) bound)
        (and (sj.derive-scoped Files Allowed Refinements Context Facts
               [returns "Erlang.erlang" "length" [List] [ev-var Name]] Proof)
          (sj.derive-scoped Files Allowed
            [[integer-bound Name "0" at-least] [Name integer] | Refinements]
            Context Facts Goal Next))))
  \\ The length fact is checked before it becomes a lexical runtime witness.
  \\ It describes the existing value, never a newly invented list.
  Files Allowed Refinements Context Facts Goal [with-list-length Name Size Proof Next] ->
    (and (sj.valid-value-in-scope? [ev-var Name] Refinements)
      (and (sj.integer-witness? Size Refinements)
        (and (sj.valid-value-in-scope? Size Refinements)
          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                 [returns "Erlang.erlang" "length" [[ev-var Name]] Size] Proof)
               (let Length (sj.normalize-value Size Refinements)
                 (and (not (sj.occurs? invalid-integer-expression Length))
                   (sj.derive-scoped Files Allowed [[list-length Name Length] | Refinements]
                     Context Facts Goal Next)))))))
  \\ Reversal with an empty accumulator preserves length and is involutive.
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "++" [Reversed [ev-cons Head [ev-nil]]] Result]
    [reverse-single-tail Original EmptyProof TailProof] ->
    (and (sj.valid-values-in-scope? [Original Reversed Head Result] Refinements)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.lists" "reverse" [Original [ev-nil]] Reversed] EmptyProof)
           (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.lists" "reverse" [Original [ev-cons Head [ev-nil]]] Result] TailProof)))
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "++" [ReversedSuffix ReversedPrefix] ReversedWhole]
    [reverse-append-order Prefix Suffix Whole Joined Pre Suf All] ->
    (sj.derive-scoped Files Allowed Refinements Context Facts
      [returns "Erlang.erlang" "++" [ReversedSuffix ReversedPrefix] ReversedWhole]
      [reverse-append-tail Prefix Suffix Whole [ev-nil] Joined Pre Suf All])
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "++" [ReversedSuffix ReversedPrefix] ReversedWhole]
    [reverse-append-tail Prefix Suffix Whole Tail Joined Pre Suf All] ->
    (and (sj.valid-values-in-scope? [Prefix Suffix Whole Tail ReversedSuffix ReversedPrefix ReversedWhole] Refinements)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "++" [Prefix Suffix] Whole] Joined)
        (and (sj.derive-scoped Files Allowed Refinements Context Facts
               [returns "Erlang.lists" "reverse" [Prefix Tail] ReversedPrefix] Pre)
          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                 [returns "Erlang.lists" "reverse" [Suffix [ev-nil]] ReversedSuffix] Suf)
               (sj.derive-scoped Files Allowed Refinements Context Facts
                 [returns "Erlang.lists" "reverse" [Whole Tail] ReversedWhole] All)))))
  Files Allowed Refinements Context Facts
    [returns "Erlang.lists" "reverse" [Reversed [ev-nil]] Original]
    [reverse-empty-involution Proof] ->
    (and (sj.valid-values-in-scope? [Original Reversed] Refinements)
      (sj.derive-scoped Files Allowed Refinements Context Facts
        [returns "Erlang.lists" "reverse" [Original [ev-nil]] Reversed] Proof))
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "length" [Reversed] Size]
    [reverse-empty-length Original ReverseProof LengthProof] ->
    (and (sj.valid-values-in-scope? [Original Reversed Size] Refinements)
      (and (sj.integer-witness? Size Refinements)
        (and (sj.derive-scoped Files Allowed Refinements Context Facts
               [returns "Erlang.lists" "reverse" [Original [ev-nil]] Reversed] ReverseProof)
             (sj.derive-scoped Files Allowed Refinements Context Facts
               [returns "Erlang.erlang" "length" [Original] Size] LengthProof))))

  \\ The checked append of two proper lists has their summed length.
  Files Allowed Refinements Context Facts Goal
    [with-append-length Left Right Name LeftSize RightSize LeftProof RightProof AppendProof Next] ->
    (and (= (sr.refinement Name Refinements) bound)
      (and (sj.valid-value-in-scope? Left Refinements)
        (and (sj.valid-value-in-scope? Right Refinements)
          (and (sj.integer-witness? LeftSize Refinements)
            (and (sj.integer-witness? RightSize Refinements)
              (and (sj.derive-scoped Files Allowed Refinements Context Facts
                     [returns "Erlang.erlang" "length" [Left] LeftSize] LeftProof)
                (and (sj.derive-scoped Files Allowed Refinements Context Facts
                       [returns "Erlang.erlang" "length" [Right] RightSize] RightProof)
                  (and (sj.derive-scoped Files Allowed Refinements Context Facts
                         [returns "Erlang.erlang" "++" [Left Right] [ev-var Name]] AppendProof)
                     (let Length (sj.normalize-value [ev-add LeftSize RightSize] Refinements)
                       (and (not (sj.occurs? invalid-integer-expression Length))
                         (sj.derive-scoped Files Allowed [[list-length Name Length] | Refinements]
                           Context Facts Goal Next)))))))))))
  \\ A successful Erlang length of a cons proves its tail is proper and has
  \\ exactly one fewer element. The premise is itself checked, not supplied by
  \\ the certificate as an unchecked runtime assumption.
  \\ A successful length of a cons cannot be less than one.
  Files Allowed Refinements Context Facts Goal [length-cons-below-one Head Tail Size Proof] ->
    (and (sj.valid-value-in-scope? Head Refinements)
      (and (sj.valid-value-in-scope? Tail Refinements)
        (and (sj.integer-witness? Size Refinements)
          (and (= (sn.integer-expression-cut (sj.normalize-value Size Refinements) "1" Refinements) below)
            (sj.derive-scoped Files Allowed Refinements Context Facts
              [returns "Erlang.erlang" "length" [[ev-cons Head Tail]] Size] Proof)))))
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "length" [Tail] [ev-add Size [ev-int "-1"]]]
    [length-cons-tail Head Proof] ->
    (and (sj.valid-value-in-scope? Head Refinements)
      (and (sj.valid-value-in-scope? Tail Refinements)
        (and (sj.valid-value-in-scope? Size Refinements)
          (and (sj.integer-witness? Size Refinements)
            (sj.derive-scoped Files Allowed Refinements Context Facts
              [returns "Erlang.erlang" "length" [[ev-cons Head Tail]] Size] Proof)))))
  Files Allowed Refinements Context Facts _ [length-empty-contradiction Size Proof] ->
    (and (sj.valid-value-in-scope? Size Refinements)
      (and (sj.integer-witness? Size Refinements)
        (and (= (sr.bounded-integer-equality Size "0" Refinements) no)
          (sj.derive-scoped Files Allowed Refinements Context Facts
            [returns "Erlang.erlang" "length" [[ev-nil]] Size] Proof))))
  Files Allowed Refinements Context Facts _
    [contradict-boolean Module Call Args TrueProof FalseProof] ->
    (and (if (sr.apply-dispatch? Context)
           (sj.allowed-call-checked? Files Module Call Args Allowed Refinements)
           (and (sj.known-call? Files Module Call Args)
                (sj.valid-values-in-scope? Args Refinements)))
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns Module Call Args [ev-atom "true"]] TrueProof)
           (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns Module Call Args [ev-atom "false"]] FalseProof)))
  Files Allowed Refinements Context Facts _ [length-nonlist-contradiction Name Size Proof] ->
    (and (= (sr.refinement Name Refinements) nonlist)
      (and (sj.valid-value-in-scope? Size Refinements)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          [returns "Erlang.erlang" "length" [[ev-var Name]] Size] Proof)))
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "length" [Tail] Size] [length-cons-tail Head Proof] ->
    (sj.derive-scoped Files Allowed Refinements Context Facts
      [returns "Erlang.erlang" "length" [Tail] [ev-add [ev-add Size [ev-int "1"]] [ev-int "-1"]]]
      [length-cons-tail Head Proof])
  Files Allowed Refinements Context Facts Goal [cases-integer Name Yes No] ->
    (and (element? (sr.refinement Name Refinements) [bound nonlist])
      (and (sj.derive-scoped Files Allowed [[Name integer] | Refinements] Context Facts Goal Yes)
           (sj.derive-scoped Files Allowed [[Name noninteger] | Refinements] Context Facts Goal No)))
  \\ Erlang's term-order comparison is a pure total-order BIF. Its output is
  \\ always exactly one of these booleans, so both checked branches cover every
  \\ comparison result without assuming which operand comes first.
  Files Allowed Refinements Context Facts Goal
    [cases-erlang-order Left Right ProofLessEqual ProofGreater] ->
    (let Args [[ev-var Left] [ev-var Right]]
         FactLessEqual [returns "Erlang.erlang" "=<" Args [ev-atom "true"]]
         FactGreater [returns "Erlang.erlang" "=<" Args [ev-atom "false"]]
      (and (sj.valid-values-in-scope? Args Refinements)
        (and (sj.derive-scoped Files Allowed Refinements Context
                [FactLessEqual | Facts] Goal ProofLessEqual)
          (sj.derive-scoped Files Allowed Refinements Context
            [FactGreater | Facts] Goal ProofGreater))))
  \\ Term order is a total preorder. Both premises are checked returns of
  \\ =<, so an undecided comparison is not used as an edge.
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "=<" [Left Right] [ev-atom "true"]]
    [erlang-order-le-trans Middle LeftProof RightProof] ->
    (and (sj.valid-values-in-scope? [Left Middle Right] Refinements)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "=<" [Left Middle] [ev-atom "true"]] LeftProof)
           (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "=<" [Middle Right] [ev-atom "true"]] RightProof)))
  \\ A checked false =< is the strict opposite direction, hence the swap is true.
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "=<" [Right Left] [ev-atom "true"]]
    [erlang-order-swap Left Right Proof] ->
    (and (sj.valid-values-in-scope? [Left Right] Refinements)
      (sj.derive-scoped Files Allowed Refinements Context Facts
        [returns "Erlang.erlang" "=<" [Left Right] [ev-atom "false"]] Proof))
  \\ Erlang's non-exact inequality is total and returns a boolean for every
  \\ pair of values. Both branches are checked; the values must be in scope.
  Files Allowed Refinements Context Facts Goal
    [cases-erlang-inequality Left Right ProofEqual ProofUnequal] ->
    (let Args [Left Right]
      (and (sj.valid-values-in-scope? Args Refinements)
        (and (sj.derive-scoped Files Allowed Refinements Context
               [[returns "Erlang.erlang" "/=" Args [ev-atom "false"]] | Facts] Goal ProofEqual)
             (sj.derive-scoped Files Allowed Refinements Context
               [[returns "Erlang.erlang" "/=" Args [ev-atom "true"]] | Facts] Goal ProofUnequal))))
  \\ Exact equality is total on Erlang terms. Both branches must be checked;
  \\ the facts give only the BIF result, not a substitution or disequality rule.
  Files Allowed Refinements Context Facts Goal
    [cases-erlang-exact-equality Left Right EqualProof UnequalProof] ->
    (let Args [[ev-var Left] [ev-var Right]]
         Equal [returns "Erlang.erlang" "=:=" Args [ev-atom "true"]]
         Unequal [returns "Erlang.erlang" "=:=" Args [ev-atom "false"]]
      (and (sj.valid-values-in-scope? Args Refinements)
        (and (sj.derive-scoped Files Allowed Refinements Context
                [Equal | Facts] Goal EqualProof)
          (sj.derive-scoped Files Allowed Refinements Context
            [Unequal | Facts] Goal UnequalProof))))
  Files Allowed Refinements Context Facts [implies [returns Module Call Args [ev-atom "true"]] _] [vacuous] ->
    (and (sj.allowed-return? Files Module Call Args [ev-atom "true"] Allowed Refinements)
      (sr.definitely-not-true? (sr.eval-call-with-facts Files Module Call Args
        (sj.eval-context Refinements Context) 1000 Facts)
        Refinements))
  Files Allowed Refinements Context Facts [implies [returns Module Call Args [ev-int Expected]] _]
    [vacuous] ->
    (and (sj.allowed-return? Files Module Call Args [ev-int Expected] Allowed Refinements)
      (sj.different-integer-return?
        (sr.eval-call-with-facts Files Module Call Args
          (sj.eval-context Refinements Context) 1000 Facts) Expected))
  Files Allowed Refinements Context Facts [implies Antecedent Consequent] [intro Proof] ->
    (sj.derive-scoped Files Allowed Refinements [Antecedent | Context] Facts Consequent Proof)
  Files Allowed Refinements Context Facts [exists Name Body] [exists-intro Value Proof] ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Value Body) Proof)))
  Files Allowed Refinements Context Facts [exists Name [returns Module Call Args [ev-var Name]]] [exists-evaluate] ->
    (and (not (sj.occurs? Name Args))
      (and (sj.allowed-call-checked? Files Module Call Args Allowed Refinements)
        (sj.success? (sr.eval-call-with-facts Files Module Call Args
          (sj.eval-context Refinements Context) 1000 Facts))))
  Files Allowed Refinements Context Facts
    [exists Name [and [returns M1 F1 Args1 [ev-var Name]] [returns M2 F2 Args2 Expected]]]
    [exists-pair-evaluate] ->
    (and (sj.name? Name)
      (and (not (sj.occurs? Name [Args1 Refinements]))
        (and (sj.allowed-call-checked? Files M1 F1 Args1 Allowed Refinements)
          (and (st.pure-call! Files M1 F1 (length Args1) [] false)
            (and (sj.allowed-return? Files M2 F2 Args2 Expected Allowed [[Name bound] | Refinements])
              (and (st.pure-call! Files M2 F2 (length Args2) [] false)
                (let NormalArgs (sj.normalize-values Args1 Refinements)
                     EvalContext (sj.eval-context Refinements Context)
                  (and (not (sj.occurs? invalid-integer-expression NormalArgs))
                    (sj.pair-evaluate
                      (sr.eval-call-with-facts Files M1 F1 NormalArgs EvalContext 1000 Facts)
                      Files M2 F2 Args2 Expected Name EvalContext Facts)))))))))
  Files Allowed Refinements Context Facts [exists-integer Name Body] [exists-integer-intro Value Proof] ->
    (and (sj.integer-witness? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Value Body) Proof)))
  Files Allowed Refinements Context Facts [exists-nonnegative-integer Name Body]
    [exists-nonnegative-integer-intro Value Proof] ->
    (and (sj.nonnegative-integer-witness? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Value Body) Proof)))
  Files Allowed Refinements Context Facts [exists-integer Name [returns Module Call Args [ev-var Name]]] [exists-integer-evaluate] ->
    (and (not (sj.occurs? Name Args))
      (and (sj.allowed-call-checked? Files Module Call Args Allowed Refinements)
        (sj.integer-success? (sr.eval-call-with-facts Files Module Call Args
          (sj.eval-context Refinements Context) 1000 Facts) Refinements)))
  Files Allowed Refinements Context Facts Goal [exists-integer-elim [exists-integer Name Body] Fresh Proof Next] ->
    (and (string? Fresh)
      (and (sj.proposition? [exists-integer Name Body])
        (and (not (sj.occurs? Fresh [Goal Allowed Refinements Context Facts [exists-integer Name Body]]))
          (and (sj.derive-scoped Files Allowed Refinements Context Facts [exists-integer Name Body] Proof)
            (sj.derive-scoped Files Allowed [[Fresh integer] | Refinements]
              [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts Goal Next)))))
  Files Allowed Refinements Context Facts Goal
    [exists-nonnegative-integer-elim [exists-nonnegative-integer Name Body] Fresh Proof Next] ->
    (and (sj.name? Fresh)
      (and (sj.proposition? [exists-nonnegative-integer Name Body])
        (and (not (sj.occurs? Fresh [Goal Allowed Refinements Context Facts [exists-nonnegative-integer Name Body]]))
          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                 [exists-nonnegative-integer Name Body] Proof)
            (sj.derive-scoped Files Allowed
              [[integer-bound Fresh "0" at-least] [Fresh integer] | Refinements]
              [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts Goal Next)))))
  Files Allowed Refinements Context Facts Goal [exists-elim [exists Name Body] Fresh Proof Next] ->
    (and (sj.name? Fresh)
      (and (sj.proposition? [exists Name Body])
        (and (not (sj.occurs? Fresh [Goal Allowed Refinements Context Facts [exists Name Body]]))
          (and (sj.derive-scoped Files Allowed Refinements Context Facts [exists Name Body] Proof)
            (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
              [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts Goal Next)))))
  Files Allowed Refinements Context Facts Goal
    [exists-reverse-equal Existence Fresh Value Args Proposition
      ExistsProof ValueProof WitnessProof Next] ->
    (sj.derive-scoped Files Allowed Refinements Context Facts Goal
      [exists-intrinsic-equal "Erlang.lists" "reverse" Existence Fresh Value Args Proposition
        ExistsProof ValueProof WitnessProof Next])
  \\ Only these two built-in list operations have this exact deterministic
  \\ witness-elimination rule.  Rewrite the requested proposition only, never
  \\ assumptions, refinements, or cached facts.
  Files Allowed Refinements Context Facts Goal
    [exists-intrinsic-equal Module Call [exists Name Body] Fresh Value Args Proposition
      ExistsProof ValueProof WitnessProof Next] ->
    (and (or (and (= Module "Erlang.lists") (= Call "reverse"))
             (and (= Module "Erlang.erlang") (= Call "++")))
      (and (sj.name? Fresh)
        (and (sj.list? Args)
          (and (= (length Args) 2)
            (and (sj.proposition? [exists Name Body])
              (and (sj.proposition? Proposition)
                (and (not (sj.occurs? Fresh [Files Allowed Refinements Context Facts Goal Value Args [exists Name Body]]))
                  (and (sj.valid-value-in-scope? Value Refinements)
                    (and (sj.capture-free? Fresh Value Proposition)
                      (and (= Goal (sj.substitute Fresh Value Proposition))
                        (and (sj.derive-scoped Files Allowed Refinements Context Facts [exists Name Body] ExistsProof)
                          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                                 [returns Module Call Args Value] ValueProof)
                            (and (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
                                   [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts
                                   [returns Module Call Args [ev-var Fresh]] WitnessProof)
                              (sj.derive-scoped Files Allowed [[Fresh bound] | Refinements]
                                [(sj.substitute Name [ev-var Fresh] Body) | Context] Facts
                                Proposition Next))))))))))))))
  \\ Two successful returns may be identified only for an explicitly audited
  \\ worker. The closure check also bars state and implicit dispatch.
  \\ Only the requested proposition is substituted: assumptions, refinements,
  \\ and scoped evaluator facts are not rewritten.
  Files Allowed Refinements Context Facts Goal
    [deterministic-return Module Call Args Name Value Proposition
      NameProof ValueProof BodyProof] ->
    (and (sj.name? Name)
      (and (element? [Name bound] Refinements)
        (and (sj.list? Args)
          (and (sj.valid-values-in-scope? Args Refinements)
            (and (sj.deterministic-worker? Files Module Call (length Args))
              (and (sj.valid-value-in-scope? Value Refinements)
                (and (not (sj.occurs? Name [Args Value]))
                  (and (sj.proposition? Proposition)
                    (and (sj.capture-free? Name Value Proposition)
                      (and (= Goal (sj.substitute Name Value Proposition))
                        (and (sj.derive-scoped Files Allowed Refinements Context Facts
                               [returns Module Call Args [ev-var Name]] NameProof)
                          (and (sj.derive-scoped Files Allowed Refinements Context Facts
                                 [returns Module Call Args Value] ValueProof)
                            (sj.derive-scoped Files Allowed Refinements Context Facts
                              Proposition BodyProof)))))))))))))
  _ _ _ Context _ Goal [hypothesis] -> (element? Goal Context)
  \\ A true conjunction forces its right operand to return true. A strict
  \\ bind there can be specialized at an independently checked result.
  Files Allowed Refinements Context Facts [returns TargetModule TargetName TargetArgs [ev-atom "true"]]
    [andalso-right-bind [returns Module Name Args [ev-atom "true"]] GuardProof
                        [returns BindModule BindName BindArgs Value] BindProof] ->
    (let Goal [returns TargetModule TargetName TargetArgs [ev-atom "true"]]
      (and (sj.allowed-return? Files TargetModule TargetName TargetArgs [ev-atom "true"] Allowed Refinements)
        (and (sj.allowed-return? Files Module Name Args [ev-atom "true"] Allowed Refinements)
          (and (sj.allowed-return? Files BindModule BindName BindArgs Value Allowed Refinements)
            (and (= Goal (sj.right-bind-claim Files Module Name Args BindModule BindName BindArgs Value))
              (and (sj.derive-scoped Files Allowed Refinements Context Facts
                     [returns Module Name Args [ev-atom "true"]] GuardProof)
                   (sj.derive-scoped Files Allowed Refinements Context Facts
                     [returns BindModule BindName BindArgs Value] BindProof)))))))
  Files Allowed Refinements Context Facts Goal [apply Antecedent Function Argument] ->
    (and (sj.proposition? Antecedent)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts [implies Antecedent Goal] Function)
           (sj.derive-scoped Files Allowed Refinements Context Facts Antecedent Argument)))
  \\ Integer equality is substitutive; the equality and rewritten goal are
  \\ checked, and the replacement must be scoped and capture-free.
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "=:=" [Left Right] [ev-atom "true"]]
    [length-results-equal List LeftProof RightProof] ->
    (and (sj.valid-values-in-scope? [List Left Right] Refinements)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "length" [List] Left] LeftProof)
           (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "length" [List] Right] RightProof)))
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "length" [List] Index]
    [length-at-equal-index Size LengthProof EqualProof] ->
    (and (sj.valid-values-in-scope? [List Index Size] Refinements)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "length" [List] Size] LengthProof)
           (sj.derive-scoped Files Allowed Refinements Context Facts
             [returns "Erlang.erlang" "=:=" [Size Index] [ev-atom "true"]] EqualProof)))
  Files Allowed Refinements Context Facts Goal [rewrite-integer Name Value Equality Proof] ->
    (and (sj.name? Name)
      (and (sj.integer-witness? [ev-var Name] Refinements)
        (and (sj.integer-witness? Value Refinements)
          (and (sj.valid-value-in-scope? Value Refinements)
            (and (not (sj.occurs? Name Value))
              (and (sj.capture-free? Name Value Goal)
                (and (sj.derive-scoped Files Allowed Refinements Context Facts
                       [returns "Erlang.erlang" "=:=" [[ev-var Name] Value] [ev-atom "true"]] Equality)
                     (sj.derive-scoped Files Allowed Refinements Context Facts
                       (sj.substitute Name Value Goal) Proof))))))))
  \\ If K = D*Q and T-K = D*R, distributivity gives T = D*(Q+R).
  Files Allowed Refinements Context Facts
    [returns "Erlang.erlang" "=:=" [Target [ev-mul Factor [ev-add Q R]]] [ev-atom "true"]]
    [factor-sum Known KnownProof DifferenceProof] ->
    (and (sj.valid-values-in-scope? [Target Factor Q R Known] Refinements)
      (and (sj.integer-witness? Target Refinements)
        (and (sj.integer-witness? Factor Refinements)
          (and (sj.integer-witness? Q Refinements)
            (and (sj.integer-witness? R Refinements)
              (and (sj.integer-witness? Known Refinements)
                (and (sj.derive-scoped Files Allowed Refinements Context Facts
                       [returns "Erlang.erlang" "=:=" [Known [ev-mul Factor Q]] [ev-atom "true"]] KnownProof)
                     (sj.derive-scoped Files Allowed Refinements Context Facts
                       [returns "Erlang.erlang" "=:="
                        [[ev-add Target [ev-var [integer-negation Known]]] [ev-mul Factor R]]
                        [ev-atom "true"]] DifferenceProof))))))))
  Files Allowed Refinements Context Facts Goal
    [andalso-part Side [returns Module Name Args [ev-atom "true"]] Proof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts
            [returns Module Name Args [ev-atom "true"]] Proof)
      (= Goal (sr.andalso-operand Files Module Name Args Side)))
  Files Allowed Refinements Context Facts Goal
    [andalso-path Path [returns Module Name Args [ev-atom "true"]] Proof] ->
    (and (sj.derive-scoped Files Allowed Refinements Context Facts
            [returns Module Name Args [ev-atom "true"]] Proof)
      (= Goal (sr.andalso-path Files Module Name Args Path)))
  \\ A successful true guard with the exact checked length/length/strict-eq
  \\ bind chain has a common nonnegative integer length. The witness, length
  \\ facts and integer bound exist only while checking Next.
  Files Allowed Refinements Context Facts Goal
    [with-equal-guard-lengths [returns Module Name [Left Right] [ev-atom "true"]]
      Fresh Proof Next] ->
    (and (sj.name? Fresh)
      (and (not (sj.occurs? Fresh [Allowed Refinements Context Facts Goal Left Right Module Name]))
        (and (sj.valid-values-in-scope? [Left Right] Refinements)
          (and (sj.equal-length-guard? Files Module Name)
            (and (sj.derive-scoped Files Allowed Refinements Context Facts
                   [returns Module Name [Left Right] [ev-atom "true"]] Proof)
              (let L [returns "Erlang.erlang" "length" [Left] [ev-var Fresh]]
                   R [returns "Erlang.erlang" "length" [Right] [ev-var Fresh]]
                   Lower (if (or (sj.cons-value? Left) (sj.cons-value? Right)) "1" "0")
                (sj.derive-scoped Files Allowed
                  [[integer-bound Fresh Lower at-least] [Fresh integer] | Refinements]
                  [L R | Context] [L R | Facts] Goal Next)))))))
  Files Allowed Refinements Context Facts Goal [with-fact Fact Proof Body] ->
    (and (sj.return? Fact)
      (and (sj.derive-scoped Files Allowed Refinements Context Facts Fact Proof)
           (sj.derive-scoped Files Allowed Refinements Context
             (sj.add-normalized-fact Fact Refinements Facts) Goal Body)))
  Files Allowed Refinements Context Facts Goal [member-cases Callback Proofs] ->
    (sj.member-cases Files Allowed Refinements Context Facts Goal Callback Proofs)
  Files _ _ Context Facts [returns Module Name [Tail] [ev-atom "true"]]
    [list-predicate-tail] ->
    (and (sj.simple-list-predicate? Files Module Name)
         (sj.has-list-cons-true? Module Name Tail (append Context Facts)))
  Files _ _ Context Facts [returns Module Name [[ev-var Tail]] [ev-atom "true"]]
    [pair-list-predicate-tail] ->
    (and (sj.pair-list-predicate? Files Module Name)
         (sj.has-pair-list-cons-true? Module Name Tail (append Context Facts)))
  Files Allowed Refinements Context Facts [returns Module Target Args Value]
    [local-forward-back Source Proof] ->
    (and (sj.local-forward? Files Module Source Target (length Args))
      (sj.derive-scoped Files Allowed Refinements Context Facts
        [returns Module Source Args Value] Proof))
  Files Allowed Refinements Context Facts Goal [evaluate-with Fact Proof] ->
    (sj.derive-scoped Files Allowed Refinements Context Facts Goal
      [with-fact Fact Proof [evaluate]])
  _ _ Refinements Context _ [returns Module Name Args Value]
    [normalize-return [hypothesis]] ->
    (and (sj.valid-values-in-scope? Args Refinements)
      (and (sj.valid-value-in-scope? Value Refinements)
        (sj.normalized-hypothesis? Module Name Args Value Refinements Context)))
  Files Allowed Refinements Context Facts [returns Module Name Args Value] [normalize-return Proof] ->
    (and (sj.valid-values-in-scope? Args Refinements)
      (and (sj.valid-value-in-scope? Value Refinements)
        (let Normalized (sj.normalize-fact [returns Module Name Args Value] Refinements)
          (and (not (sj.occurs? invalid-integer-expression Normalized))
            (sj.derive-scoped Files Allowed Refinements Context Facts Normalized Proof)))))
  Files Allowed Refinements Context Facts [returns Module Name Args Value] [evaluate-known] ->
    (and (sj.known-call? Files Module Name Args)
      (and (if (sr.apply-dispatch? Context)
             (sj.allowed-call-checked? Files Module Name Args Allowed Refinements)
             (sj.valid-values-in-scope? Args Refinements))
        (and (sj.valid-value-in-scope? Value Refinements)
          (let EvalContext (sj.eval-context Refinements Context)
            (sj.exact-return? (sr.eval-call-with-facts Files Module Name Args EvalContext 1000 Facts)
                              Value EvalContext)))))
  Files Allowed Refinements Context Facts [returns Module Name Args Value] [evaluate-integer-normalized] ->
    (and (sj.allowed-return? Files Module Name Args Value Allowed Refinements)
      (let EvalContext (sj.eval-context Refinements Context)
        (sj.normalized-integer-return?
          (sr.eval-call-with-facts Files Module Name Args EvalContext 1000 Facts)
          Value Refinements)))
  Files Allowed Refinements Context Facts [returns Module Name Args Value] [evaluate] ->
    (and (sj.allowed-return? Files Module Name Args Value Allowed Refinements)
      (= (sr.eval-call-with-facts Files Module Name Args
            (sj.eval-context Refinements Context) 1000 Facts) [ok Value]))
  \\ Quotient induction for the Integer digits round trip. The certificate's
  \\ recursive call is admitted only when its base is the law's base and its
  \\ argument is that dividend's truncating quotient. base >= 2 and the zero
  \\ clause before the call make the quotient strictly smaller.
  Files _ Refinements _ _ Goal
    [quotient-induction [digits Quotient BaseArg | _] [undigits ListArg UndigitsBase | _]] ->
    (= (sj.quotient-round-trip? Files Refinements Goal Quotient BaseArg ListArg UndigitsBase) true)
  \\ Sort follows split and merge using only checked =< facts.
  Files _ Refinements _ _
    [implies [returns RM RN Args [ev-atom "true"]]
             [returns EM EN Args [ev-atom "true"]]]
    [follow-split-merge] ->
    (ssort.prove Files RM RN EM EN Args)
  _ _ _ _ _ _ _ -> false)


\\ The recursive digits step is the strictly smaller quotient integer-tdiv(n, base)
\\ at the same base. digits(Q, Q, ...) reuses the quotient as the base, so it is
\\ not admitted. undigits may recurse only on the list tail, not the product.
(define sj.quotient-round-trip?
  Files Refinements [returns Module "digits_round_trip:ensures" [N B] [ev-atom "true"]]
    Quotient BaseArg ListArg UndigitsBase ->
    (cond
      ((not (and (sj.integer-witness? N Refinements) (sj.integer-witness? B Refinements)))
       "witness")
      ((not (sj.admitted-quotient-certificate? Quotient BaseArg ListArg UndigitsBase N B Refinements))
       "certificate")
      ((not (sj.division-step-obligations? N B Refinements)) "numeric")
      ((not (sj.digits-entry? Files N B Refinements)) "digits-entry")
      ((not (sj.digits-worker-step? Files N B Refinements)) "digits-worker")
      ((not (sj.undigits-entry? Files B Refinements)) "undigits-entry")
      ((not (sj.undigits-worker? Files N B Refinements)) "undigits-worker")
      ((not (sj.round-trip-ensures? Files Module N B Refinements)) "ensures")
      (true true))
  _ _ _ _ _ _ _ -> "goal")

(define sj.admitted-quotient-certificate?
  Quotient BaseArg ListArg UndigitsBase N B Refinements ->
    (and (= Quotient [ev-var [integer-tdiv N B]])
      (and (= BaseArg B)
        (and (= ListArg [ev-var "tail"])
          (and (= UndigitsBase B)
            (= (sn.integer-expression-cut B "2" Refinements) at-least))))))

(define sj.division-step-obligations?
  N B Refinements ->
    (let Q [ev-var [integer-tdiv N B]]
         R [ev-var [integer-trem N B]]
         Product (sn.numeric "*" [Q B] Refinements)
      (and (= (sn.numeric "=<" [R [ev-var [integer-negation B]]] Refinements) [ok [ev-atom "false"]])
        (and (= (sn.numeric ">=" [R B] Refinements) [ok [ev-atom "false"]])
          (and (= (hd Product) ok)
            (= (sn.numeric "+" [R (hd (tl Product))] Refinements) [ok N]))))))

(define sj.digits-entry?
  Files N B Refinements ->
    (let Records (sj.function-records Files "Elixir.Integer" "digits" 2 [N B] Refinements "digits" 3)
      (and (= (sj.only-call Records) [N B [ev-nil]])
           (sj.zero-before-call? Records [ev-cons [ev-int "0"] [ev-nil]]))))

(define sj.digits-worker-step?
  Files N B Refinements ->
    (let Acc [ev-var "acc"]
         Q [ev-var [integer-tdiv N B]]
         R [ev-var [integer-trem N B]]
         Records (sj.function-records Files "Elixir.Integer" "digits" 3 [N B Acc] Refinements "digits" 3)
      (and (= (sj.only-call Records) [Q B [ev-cons R Acc]])
           (sj.zero-before-call? Records Acc))))

(define sj.undigits-entry?
  Files B Refinements ->
    (let L [ev-var "list"]
         Records (sj.function-records Files "Elixir.Integer" "undigits" 2 [L B] Refinements "undigits" 3)
      (= (sj.only-call Records) [L B [ev-int "0"]])))

(define sj.undigits-worker?
  Files N B Refinements ->
    (let Acc [ev-var "acc"]
         Context (sj.worker-context Refinements)
         Records (sj.function-records Files "Elixir.Integer" "undigits" 3
                   [[ev-var "list"] B Acc] Context "undigits" 3)
         Found (sj.only-call Records)
         Sum (sj.positional-sum Acc B Context)
      (and (not (= Found missing))
        (and (not (= Sum missing))
          (and (= Found [[ev-var "tail"] B Sum])
            (and (not (= (hd Found) Sum))
              (and (sj.nil-returns? Records Acc)
                   (sj.remainder-clause-covered? Records [ev-var [integer-trem N B]] B Found Files "Elixir.Integer" Context))))))))

(define sj.worker-context
  Refinements -> [["digit" integer] ["acc" integer] | Refinements])

(define sj.positional-sum
  Acc Base Context ->
    (let Product (sn.numeric "*" [Acc Base] Context)
      (if (= (hd Product) ok)
        (let Sum (sn.numeric "+" [(hd (tl Product)) [ev-var "digit"]] Context)
          (if (= (hd Sum) ok) (hd (tl Sum)) missing))
        missing)))

(define sj.function-records
  Files Module Name Arity Values Context CallName CallArity ->
    (if (and (sr.has-def? Files Module Name Arity)
             (= (sr.get-or (sr.lookup-def Files Module Name Arity) "purity" missing) "pure"))
      (let Def (sr.lookup-def Files Module Name Arity)
           Params (sr.array (sr.get Def "params"))
        (if (= (length Params) (length Values))
          (sj.clause-records (sr.get Def "body") (sr.environment Params Values)
            CallName CallArity Files Module Context)
          []))
      []))

(define sj.clause-records
  Node Env CallName CallArity Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (cond
        ((= Kind "match")
         (let Values (sj.value-list (sr.array (sr.get Node "expressions")) Env Files Module Context)
           (if (= Values missing) []
             (sj.records-of (sr.array (sr.get Node "cases")) Values Env
               CallName CallArity Files Module Context))))
        ((= Kind "bind")
         (sj.clause-records (sr.get Node "body") (sj.after-bind-env Node Env Files Module Context)
           CallName CallArity Files Module Context))
        (true []))))

(define sj.records-of
  [] _ _ _ _ _ _ _ -> []
  [Case | More] Values Env CallName CallArity Files Module Context ->
    (let Patterns (sr.array (sr.get Case "patterns"))
         Guard (sr.get-or Case "guard" missing)
         Env2 (append (sj.pattern-env Patterns Values) Env)
         Body (sr.get Case "body")
         Calls (sj.calls-in Body Env2 CallName CallArity Files Module Context)
         Ret (sj.straight-return Body Env2 Files Module Context)
      (append [[Patterns Guard Calls Ret Env2]]
        (append (sj.clause-records Body Env2 CallName CallArity Files Module Context)
          (sj.records-of More Values Env CallName CallArity Files Module Context)))))

(define sj.calls-in
  Node Env CallName CallArity Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (cond
        ((= Kind "local_call") (sj.record-call Node Env CallName CallArity Files Module Context))
        ((= Kind "bind")
         (append (sj.record-call-if (sr.get Node "computation") Env CallName CallArity Files Module Context)
           (sj.calls-in (sr.get Node "body") (sj.after-bind-env Node Env Files Module Context)
             CallName CallArity Files Module Context)))
        ((= Kind "match") [])
        (true []))))

(define sj.record-call-if
  Node Env CallName CallArity Files Module Context ->
    (if (= (sr.get-or Node "kind" missing) "local_call")
      (sj.record-call Node Env CallName CallArity Files Module Context)
      []))

(define sj.record-call
  Node Env CallName CallArity Files Module Context ->
    (let Args (sr.array (sr.get Node "args"))
      (if (and (= (sr.get-or Node "name" missing) CallName) (= (length Args) CallArity))
        (let Values (sj.value-list Args Env Files Module Context)
          (if (= Values missing) [] [Values]))
        [])))

(define sj.straight-return
  Node Env Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (cond
        ((= Kind "return")
         (let Values (sj.value-list (sr.array (sr.get Node "values")) Env Files Module Context)
           (if (and (not (= Values missing)) (= (length Values) 1)) (hd Values) missing)))
        ((= Kind "bind")
         (sj.straight-return (sr.get Node "body") (sj.after-bind-env Node Env Files Module Context)
           Files Module Context))
        (true missing))))

(define sj.ok-value
  [ok Value] -> Value
  _ -> missing)

(define sj.after-bind-env
  Node Env Files Module Context ->
    (let Comp (sr.get Node "computation")
         Kind (sr.get-or Comp "kind" missing)
         Vars (sr.array (sr.get Node "vars"))
      (if (element? Kind ["local_call" "fun_call" "match"]) Env
        (let Value (sj.ok-value (sj.safe-eval Comp Env Files Module Context))
          (if (= Value missing) Env
            (trap-error (sc.bind-results Vars [Value] Env) (/. Error Env)))))))

(define sj.safe-eval
  Node Env Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (cond
        ((element? Kind ["local_call" "fun_call" "match"]) blocked)
        ((= Kind "remote_call")
         (if (= (sr.get-or Node "module" missing) "Erlang.erlang")
           (let Args (sj.value-list (sr.array (sr.get Node "args")) Env Files Module Context)
             (if (= Args missing) blocked
               (trap-error (sr.builtin (sr.get Node "name") Args Context) (/. Error blocked))))
           blocked))
        ((= Kind "andalso")
         (sj.safe-and (sj.safe-eval (sr.get Node "left") Env Files Module Context)
           Node Env Files Module Context))
        ((= Kind "orelse")
         (sj.safe-or (sj.safe-eval (sr.get Node "left") Env Files Module Context)
           Node Env Files Module Context))
        ((= Kind "bind")
         (sj.safe-eval (sr.get Node "body") (sj.after-bind-env Node Env Files Module Context)
           Files Module Context))
        (true (trap-error (sr.eval Node Env Files Module Context 40) (/. Error blocked))))))

(define sj.safe-and
  [ok [ev-atom "true"]] Node Env Files Module Context ->
    (sj.safe-eval (sr.get Node "right") Env Files Module Context)
  [ok [ev-atom "false"]] _ _ _ _ _ -> [ok [ev-atom "false"]]
  Other _ _ _ _ _ -> Other)

(define sj.safe-or
  [ok [ev-atom "true"]] _ _ _ _ _ -> [ok [ev-atom "true"]]
  [ok [ev-atom "false"]] Node Env Files Module Context ->
    (sj.safe-eval (sr.get Node "right") Env Files Module Context)
  Other _ _ _ _ _ -> Other)

(define sj.safe-value
  Node Env Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (if (= Kind "cons")
        (let Head (sj.safe-value (sr.get Node "head") Env Files Module Context)
             Tail (sj.safe-value (sr.get Node "tail") Env Files Module Context)
          (if (or (= Head missing) (= Tail missing)) missing [ev-cons Head Tail]))
        (trap-error (sr.eval-value Node Env)
          (/. Error (sj.ok-value (sj.safe-eval Node Env Files Module Context)))))))

(define sj.value-list
  [] _ _ _ _ -> []
  [Node | More] Env Files Module Context ->
    (let Value (sj.safe-value Node Env Files Module Context)
         Rest (sj.value-list More Env Files Module Context)
      (if (or (= Value missing) (= Rest missing)) missing [Value | Rest])))

(define sj.pattern-env
  [] [] -> []
  [Pattern | Patterns] [Value | Values] ->
    (append (sj.pattern-bind Pattern Value) (sj.pattern-env Patterns Values))
  _ _ -> [])

(define sj.pattern-bind
  Pattern Value ->
    (let Kind (sr.get-or Pattern "kind" missing)
      (cond
        ((= Kind "var") [[(sr.binder Pattern) Value]])
        ((= Kind "cons")
         (append (sj.pattern-bind (sr.get Pattern "head") [ev-var "digit"])
                 (sj.pattern-bind (sr.get Pattern "tail") [ev-var "tail"])))
        (true []))))

(define sj.only-call
  Records ->
    (let Calls (sj.all-calls Records)
      (if (= (length Calls) 1) (hd Calls) missing)))

(define sj.all-calls
  [] -> []
  [[_ _ Calls _ _] | More] -> (append Calls (sj.all-calls More)))

(define sj.zero-before-call?
  Records Expected -> (sj.zero-seen? Records Expected false))

(define sj.zero-seen?
  [] _ _ -> false
  [[Patterns _ Calls Return _] | More] Expected Seen ->
    (if (not (= Calls []))
      (and Seen (= Return missing))
      (sj.zero-seen? More Expected
        (or Seen (and (sj.has-integer-pattern? Patterns "0") (= Return Expected))))))

(define sj.has-integer-pattern?
  [] _ -> false
  [Pattern | More] Text ->
    (or (sj.node-integer? Pattern Text) (sj.has-integer-pattern? More Text)))

(define sj.node-integer?
  Node Text ->
    (and (= (sr.get-or Node "kind" missing) "integer")
         (trap-error (= (sr.integer (sr.get Node "value")) Text) (/. Error false))))

(define sj.nil-returns?
  [] _ -> false
  [[Patterns _ Calls Return _] | More] Acc ->
    (if (and (sj.has-kind-pattern? Patterns "nil") (and (= Calls []) (= Return Acc)))
      true
      (sj.nil-returns? More Acc)))

(define sj.has-kind-pattern?
  [] _ -> false
  [Pattern | More] Kind ->
    (or (= (sr.get-or Pattern "kind" missing) Kind) (sj.has-kind-pattern? More Kind)))

(define sj.has-cons-pattern?
  Patterns -> (sj.has-kind-pattern? Patterns "cons"))

(define sj.remainder-clause-covered?
  [] _ _ _ _ _ _ -> false
  [[Patterns Guard Calls _ Env] | More] R B Expected Files Module Context ->
    (if (not (sj.has-cons-pattern? Patterns))
      (sj.remainder-clause-covered? More R B Expected Files Module Context)
      (let Decision (sj.guard-result Guard Env R Files Module Context)
        (cond
          ((= Decision false)
           (sj.remainder-clause-covered? More R B Expected Files Module Context))
          ((= Decision true)
           (and (= Calls [Expected])
                (sj.no-other-cons? More R B Expected Files Module Context)))
          (true false)))))

(define sj.no-other-cons?
  [] _ _ _ _ _ _ -> true
  [[Patterns Guard Calls _ Env] | More] R B Expected Files Module Context ->
    (if (not (sj.has-cons-pattern? Patterns))
      (sj.no-other-cons? More R B Expected Files Module Context)
      (let Decision (sj.guard-result Guard Env R Files Module Context)
        (and (= Decision false)
             (sj.no-other-cons? More R B Expected Files Module Context)))))

(define sj.guard-result
  missing _ _ _ _ _ -> true
  Guard Env R Files Module Context ->
    (let Result (sj.safe-eval Guard (sj.rebind-digit Env R) Files Module Context)
      (cond
        ((= Result [ok [ev-atom "true"]]) true)
        ((= Result [ok [ev-atom "false"]]) false)
        (true unknown))))

(define sj.rebind-digit
  [] _ -> []
  [[Id [ev-var "digit"]] | More] R -> [[Id R] | More]
  [Pair | More] R -> [Pair | (sj.rebind-digit More R)])

(define sj.round-trip-ensures?
  Files Module N B Context ->
    (and (sr.has-def? Files Module "digits_round_trip:ensures" 2)
      (let Def (sr.lookup-def Files Module "digits_round_trip:ensures" 2)
           Params (sr.array (sr.get Def "params"))
        (and (= (sr.get-or Def "purity" missing) "pure")
          (and (= (length Params) 2)
            (sj.round-trip-chain (sr.get Def "body") (sr.environment Params [N B])
              N B Files Module Context digits))))))

(define sj.round-trip-chain
  Node Env N B Files Module Context digits ->
    (if (and (= (sr.get-or Node "kind" missing) "bind") (= (length (sr.array (sr.get Node "vars"))) 1))
      (if (sj.remote-named? (sr.get Node "computation") "Elixir.Integer" "digits" [N B] Env Files Module Context)
        (sj.round-trip-chain (sr.get Node "body")
          [[(sr.binder (hd (sr.array (sr.get Node "vars")))) [ev-var "digits-result"]] | Env]
          N B Files Module Context undigits)
        false)
      false)
  Node Env N B Files Module Context undigits ->
    (if (and (= (sr.get-or Node "kind" missing) "bind") (= (length (sr.array (sr.get Node "vars"))) 1))
      (if (sj.remote-named? (sr.get Node "computation") "Elixir.Integer" "undigits"
            [[ev-var "digits-result"] B] Env Files Module Context)
        (sj.round-trip-chain (sr.get Node "body")
          [[(sr.binder (hd (sr.array (sr.get Node "vars")))) [ev-var "undigits-result"]] | Env]
          N B Files Module Context compare)
        false)
      false)
  Node Env N B Files Module Context compare ->
    (sj.comparison-of? Node Env N [ev-var "undigits-result"] Files Module Context)
  _ _ _ _ _ _ _ _ -> false)

(define sj.remote-named?
  Node Module Name Expected Env Files ModuleContext Context ->
    (and (= (sr.get-or Node "kind" missing) "remote_call")
      (and (= (sr.get-or Node "module" missing) Module)
        (and (= (sr.get-or Node "name" missing) Name)
          (let Args (sr.array (sr.get Node "args"))
            (and (= (length Args) (length Expected))
                 (= (sj.value-list Args Env Files ModuleContext Context) Expected)))))))

(define sj.comparison-of?
  Node Env N Result Files Module Context ->
    (let Kind (sr.get-or Node "kind" missing)
      (cond
        ((= Kind "remote_call") (sj.same-comparison? Node Env N Result Files Module Context))
        ((= Kind "return")
         (let Values (sr.array (sr.get Node "values"))
           (and (= (length Values) 1)
             (sj.comparison-of? (hd Values) Env N Result Files Module Context))))
        (true false))))

(define sj.same-comparison?
  Node Env N Result Files Module Context ->
    (and (= (sr.get-or Node "module" missing) "Erlang.erlang")
      (and (= (sr.get-or Node "name" missing) "=:=")
        (let Args (sr.array (sr.get Node "args"))
             Sides (sj.value-list Args Env Files Module Context)
          (and (= (length Args) 2)
            (or (= Sides [Result N]) (= Sides [N Result])))))))

(define sj.deterministic-worker?
  Files "Erlang.lists" "seq_loop" 4 ->
    (sj.sequence-worker-closure? Files "seq_loop" 4 [])
  Files Module "set_leaf_1" 3 ->
    (and (element? Module ["Erlang.array" "Erlang.shen_otp_array_workers"])
         (st.pure-call! Files Module "set_leaf_1" 3 [] false))
  _ _ _ _ -> false)

\\ Restrict the sequence witness rule to list-building source closures.
\\ A pure map traversal could still return different orders.
(define sj.sequence-worker-closure?
  Files Name Arity Seen ->
    (let Key [Name Arity]
      (if (element? Key Seen) true
        (and (sr.has-def? Files "Erlang.lists" Name Arity)
          (let Def (sr.lookup-def Files "Erlang.lists" Name Arity)
            (and (= (sr.get Def "purity") "pure")
              (and (= (sr.get-or Def "dispatches" jfalse) jfalse)
                (sj.sequence-worker-scan? (sr.get Def "body") Files [Key | Seen]))))))))

(define sj.sequence-worker-scan?
  [jo Fields] Files Seen ->
    (and (sj.sequence-worker-node? (sr.get-or [jo Fields] "kind" missing) [jo Fields] Files Seen)
         (sj.sequence-worker-fields? Fields Files Seen))
  [ja Values] Files Seen -> (sj.sequence-worker-items? Values Files Seen)
  _ _ _ -> true)

(define sj.sequence-worker-fields?
  [] _ _ -> true
  [[_ Value] | More] Files Seen ->
    (and (sj.sequence-worker-scan? Value Files Seen)
         (sj.sequence-worker-fields? More Files Seen)))

(define sj.sequence-worker-items?
  [] _ _ -> true
  [Value | More] Files Seen ->
    (and (sj.sequence-worker-scan? Value Files Seen)
         (sj.sequence-worker-items? More Files Seen)))

(define sj.sequence-worker-node?
  "local_call" Node Files Seen ->
    (sj.sequence-worker-closure? Files (sr.get Node "name")
      (length (sr.array (sr.get Node "args"))) Seen)
  "remote_call" Node _ _ ->
    (and (= (sr.get Node "module") "Erlang.erlang")
      (and (= (sr.get Node "purity") "pure")
        (and (= (sr.get-or Node "dispatches" jfalse) jfalse)
          (let Arity (length (sr.array (sr.get Node "args")))
            (sj.sequence-worker-bif? (sr.get Node "name") Arity)))))
  Kind _ _ _ ->
    (element? Kind [missing "atom" "bind" "cons" "integer" "match" "nil" "raise"
                    "return" "var"]))

(define sj.sequence-worker-bif?
  "is_integer" 1 -> true
  "-" 1 -> true
  Name 2 -> (element? Name ["+" "-" "*" "div" "rem" "=:=" ">="])
  _ _ -> false)

(define sj.enumerate-byte
  _ _ _ 256 -> true
  Files Variable Goal N ->
    (and (sj.capture-free? Variable [ev-int (sn.small-decimal N)] Goal)
      (and (sj.derive-scoped Files [validated-calls] [] [] []
             (sj.substitute Variable [ev-int (sn.small-decimal N)] Goal) [evaluate-known])
           (sj.enumerate-byte Files Variable Goal (+ N 1)))))

\\ Each step uses the same proof program on all 256 one-byte extensions.
\\ Its only induction hypothesis is for the proper binary suffix.
(define sj.induct-binary-byte
  _ _ _ _ _ _ _ _ _ 256 -> true
  Files Allowed Refinements Context Facts Name Body Tail Proof Byte ->
    (let Input [ev-var [byte-prefix [(sn.small-decimal Byte)] [ev-var Tail]]]
      (and (sj.binary-branch Files Allowed Refinements Context Facts Name Body Input Proof)
           (sj.induct-binary-byte Files Allowed Refinements Context Facts
             Name Body Tail Proof (+ Byte 1)))))

\\ Branch templates can name the exact input in an explicit fact. Expand
\\ the marker before checking the proof; it never enters the judgment.
(define sj.binary-branch
  Files Allowed Refinements Context Facts Name Body Input [binary-branch Label Proof] ->
    (and (sj.name? Label)
      (and (sj.capture-free? Name Input Body)
        (sj.derive-scoped Files Allowed Refinements Context Facts
          (sj.substitute Name Input Body)
          (sj.replace-exact [binary-input Label] Input Proof))))
  Files Allowed Refinements Context Facts Name Body Input Proof ->
    (and (sj.capture-free? Name Input Body)
      (sj.derive-scoped Files Allowed Refinements Context Facts
        (sj.substitute Name Input Body) Proof)))
(define sj.pair-evaluate
  [ok Value] Files Module Call Args Expected Name EvalContext Facts ->
    (let NormalArgs (sj.normalize-values (sj.substitute Name Value Args) EvalContext)
      (and (not (sj.occurs? invalid-integer-expression NormalArgs))
        (sj.exact-return?
          (sr.eval-call-with-facts Files Module Call NormalArgs EvalContext 1000 Facts)
          (sj.substitute Name Value Expected) EvalContext)))
  _ _ _ _ _ _ _ _ _ -> false)

(define sj.exact-return?
  [ok Actual] Expected Context -> (sj.same-return-value? Actual Expected Context)
  _ _ _ -> false)

(define sj.normalized-integer-return?
  [ok Actual] Expected Refinements ->
    (and (sj.integer-witness? Actual Refinements)
      (and (sj.integer-witness? Expected Refinements)
        (let Normalized (sj.normalize-value Actual Refinements)
          (and (not (sj.occurs? invalid-integer-expression Normalized))
               (= Normalized (sj.normalize-value Expected Refinements))))))
  _ _ _ -> false)

\\ Return facts preserve representation, including any map ordering.
\\ Integer literal equality follows only from checked adjacent cuts.
(define sj.same-return-value?
  Value Value _ -> true
  Value [ev-int Number] Context ->
    (and (= (sr.integer-status Value Context) yes)
         (= (sr.bounded-integer-equality Value Number Context) yes))
  [ev-int Number] Value Context ->
    (and (= (sr.integer-status Value Context) yes)
         (= (sr.bounded-integer-equality Value Number Context) yes))
  [ev-cons AH AT] [ev-cons EH ET] Context ->
    (and (sj.same-return-value? AH EH Context) (sj.same-return-value? AT ET Context))
  [ev-tuple Actual] [ev-tuple Expected] Context ->
    (sj.same-return-elements? Actual Expected Context)
  _ _ _ -> false)

(define sj.same-return-elements?
  [] [] _ -> true
  [Actual | ActualRest] [Expected | ExpectedRest] Context ->
    (and (sj.same-return-value? Actual Expected Context)
         (sj.same-return-elements? ActualRest ExpectedRest Context))
  _ _ _ -> false)

\\ Auxiliary propositions are closed and refer only to known, validated calls.
(define sj.refinement-names
  [] -> []
  [[Name _] | More] -> [Name | (sj.refinement-names More)]
  [_ | More] -> (sj.refinement-names More))

\\ Follow strict prefixes, a decided match, and the continuation of a
\\ concrete list test. Never cross catch/try or an unresolved guard.
(define sj.required-call?
  _ Module Name Args Module Name Args Fuel -> (> Fuel 0)
  Files Module Name Args TargetModule TargetName TargetArgs Fuel ->
    (if (<= Fuel 0) false
      (if (or (sr.runtime-builtin? Module Name (length Args))
              (not (sr.has-def? Files Module Name (length Args))))
        false
        (let Definition (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Definition "params")) Args)
          (sj.required-node? Files Module (sr.get Definition "body") Env
            TargetModule TargetName TargetArgs (- Fuel 1))))))

(define sj.required-node?
  Files Module Node Env TargetModule TargetName TargetArgs Fuel ->
    (if (<= Fuel 0) false
      (sj.required-node-kind? (sr.get Node "kind") Files Module Node Env
        TargetModule TargetName TargetArgs (- Fuel 1))))

(define sj.required-node-kind?
  "andalso" Files Module Node Env TM TN TA Fuel ->
    (sj.required-node? Files Module (sr.get Node "left") Env TM TN TA Fuel)
  "bind" Files Module Node Env TM TN TA Fuel ->
    (or (sj.required-node? Files Module (sr.get Node "computation") Env TM TN TA Fuel)
      (sj.required-after-list-test Files Module Node Env TM TN TA Fuel))
  "match" Files Module Node Env TM TN TA Fuel ->
    (sj.required-matched-cases? Files Module (sr.array (sr.get Node "cases"))
      (sr.eval-values (sr.array (sr.get Node "expressions")) Env)
      Env TM TN TA Fuel)
  "local_call" Files Module Node Env TM TN TA Fuel ->
    (sj.required-call? Files Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) TM TN TA Fuel)
  "remote_call" Files _ Node Env TM TN TA Fuel ->
    (sj.required-call? Files (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env) TM TN TA Fuel)
  _ _ _ _ _ _ _ _ _ -> false)

\\ Only a concrete list-type test may be skipped; no callback or other
\\ computation is evaluated speculatively by this syntactic check.
(define sj.required-after-list-test
  Files Module Node Env TM TN TA Fuel ->
    (let Test (sr.get Node "computation")
         Vars (sr.array (sr.get Node "vars"))
      (and (= (sr.get Test "kind") "remote_call")
        (and (= (sr.get Test "module") "Erlang.erlang")
          (and (= (sr.get Test "name") "is_list")
            (and (= (length Vars) 1)
              (sj.required-after-list-result
                (sr.eval Test Env Files Module [] 32)
                Files Module Node Env (hd Vars) TM TN TA Fuel)))))))

(define sj.required-after-list-result
  [ok [ev-atom Truth]] Files Module Node Env Var TM TN TA Fuel ->
    (and (element? Truth ["true" "false"])
      (sj.required-node? Files Module (sr.get Node "body")
        (sr.bind-value Var [ev-atom Truth] Env) TM TN TA Fuel))
  _ _ _ _ _ _ _ _ _ _ -> false)

(define sj.required-matched-cases?
  _ _ [] _ _ _ _ _ _ -> false
  Files Module [Case | More] Values Env TM TN TA Fuel ->
    (sj.required-after-match
      (sr.match-patterns (sr.array (sr.get Case "patterns")) Values
        (sc.pattern-match-context Env []))
      Files Module Case More Values Env TM TN TA Fuel))

(define sj.required-after-match
  [matched Bindings] Files Module Case _ _ Env TM TN TA Fuel ->
    (let BranchEnv (append Bindings Env)
         Guard (sr.get-or Case "guard" missing)
      (and (or (= Guard missing)
               (= (sr.eval Guard BranchEnv Files Module [] 32) [ok [ev-atom "true"]]))
        (sj.required-node? Files Module (sr.get Case "body") BranchEnv TM TN TA Fuel)))
  no Files Module _ More Values Env TM TN TA Fuel ->
    (sj.required-matched-cases? Files Module More Values Env TM TN TA Fuel)
  _ _ _ _ _ _ _ _ _ _ _ -> false)

(define sj.right-bind-claim
  Files Module Name Args BindModule BindName BindArgs Value ->
    (if (or (sr.runtime-builtin? Module Name (length Args))
            (not (sr.has-def? Files Module Name (length Args))))
      missing
      (let Definition (sr.lookup-def Files Module Name (length Args))
           Body (sr.get Definition "body")
        (if (= (sr.get Body "kind") "andalso")
          (sj.right-bind-node (sr.get Body "right") Module
            (sr.environment (sr.array (sr.get Definition "params")) Args)
            BindModule BindName BindArgs Value)
          missing))))

(define sj.right-bind-node
  Node Module Env BindModule BindName BindArgs Value ->
    (if (and (= (sr.get Node "kind") "bind")
             (sj.exact-call-node? Module (sr.get Node "computation") Env BindModule BindName BindArgs))
      (sj.right-bind-body (sr.array (sr.get Node "vars")) (sr.get Node "body") Module Env Value)
      missing))

(define sj.right-bind-body
  [Var] Body Module Env Value ->
    (if (= (sr.get Var "kind") "var")
      (sr.direct-return-claim (sr.get Body "kind") Body Module (sr.bind-value Var Value Env))
      missing)
  _ _ _ _ _ -> missing)

(define sj.required-bind-call?
  Files Module Name Args M1 N1 A1 M2 N2 A2 State Fuel ->
    (if (<= Fuel 0) false
      (if (or (sr.runtime-builtin? Module Name (length Args))
              (not (sr.has-def? Files Module Name (length Args))))
        false
        (let Definition (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Definition "params")) Args)
          (sj.required-bind-node? Files Module (sr.get Definition "body") Env
            M1 N1 A1 M2 N2 A2 State (- Fuel 1))))))

(define sj.required-bind-node?
  Files Module Node Env M1 N1 A1 M2 N2 A2 State Fuel ->
    (if (<= Fuel 0) false
      (sj.required-bind-kind? (sr.get Node "kind") Files Module Node Env
        M1 N1 A1 M2 N2 A2 State (- Fuel 1))))

(define sj.required-bind-kind?
  "andalso" Files Module Node Env M1 N1 A1 M2 N2 A2 State Fuel ->
    (sj.required-bind-node? Files Module (sr.get Node "left") Env
      M1 N1 A1 M2 N2 A2 State Fuel)
  "bind" Files Module Node Env M1 N1 A1 M2 N2 A2 State Fuel ->
    (let Computation (sr.get Node "computation")
         Vars (sr.array (sr.get Node "vars"))
      (or (and (sj.exact-call-node? Module Computation Env M1 N1 A1)
            (and (= (length Vars) 1)
              (and (= (sr.get (hd Vars) "kind") "var")
                (sj.required-node? Files Module (sr.get Node "body")
                  (sr.bind-value (hd Vars) [ev-var State] Env) M2 N2 A2 Fuel))))
          (sj.required-bind-node? Files Module Computation Env
            M1 N1 A1 M2 N2 A2 State Fuel)))
  "local_call" Files Module Node Env M1 N1 A1 M2 N2 A2 State Fuel ->
    (sj.required-bind-call? Files Module (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env)
      M1 N1 A1 M2 N2 A2 State Fuel)
  "remote_call" Files _ Node Env M1 N1 A1 M2 N2 A2 State Fuel ->
    (sj.required-bind-call? Files (sr.get Node "module") (sr.get Node "name")
      (sr.eval-values (sr.array (sr.get Node "args")) Env)
      M1 N1 A1 M2 N2 A2 State Fuel)
  _ _ _ _ _ _ _ _ _ _ _ _ _ -> false)

(define sj.exact-call-node?
  Module Node Env M N Args ->
    (let Kind (sr.get Node "kind")
      (and (or (and (= Kind "local_call") (= Module M))
               (and (= Kind "remote_call") (= (sr.get Node "module") M)))
        (and (= (sr.get Node "name") N)
             (= (sr.eval-values (sr.array (sr.get Node "args")) Env) Args)))))

(define sj.replace-exact
  Old New Old -> New
  Old New [X | Xs] -> [(sj.replace-exact Old New X) | (sj.replace-exact Old New Xs)]
  _ _ X -> X)

\\ Unknown intermediate values are analysis markers, not Erlang values and
\\ never enter a return proposition. They prevent accidentally identifying a
\\ shadowed variable with the preserved first argument.
(define sj.analysis-bind
  [] Env -> Env
  [Binder | More] Env -> (sj.analysis-bind More [[Binder [ev-analysis-unknown]] | Env]))

(define sj.tail-branches-call?
  Files Module Name Args TM TN First Fuel ->
    (if (<= Fuel 0) false
      (if (or (not (= Module TM))
              (or (sr.runtime-builtin? Module Name (length Args))
                  (not (sr.has-def? Files Module Name (length Args)))))
        false
        (let Def (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Def "params")) Args)
          (sj.tail-branches-node? Module (sr.get Def "body") Env TM TN First (- Fuel 1))))))

(define sj.tail-branches-node?
  Module Node Env TM TN First Fuel ->
    (if (<= Fuel 0) false
      (sj.tail-branches-kind? (sr.get Node "kind") Module Node Env TM TN First (- Fuel 1))))

(define sj.tail-branches-kind?
  "raise" _ _ _ _ _ _ _ -> true
  "local_call" Module Node Env TM TN First _ ->
    (and (= Module TM)
      (and (= (sr.get Node "name") TN)
        (let Args (sr.eval-values (sr.array (sr.get Node "args")) Env)
          (and (= (length Args) 4) (= (hd Args) First)))))
  "bind" Module Node Env TM TN First Fuel ->
    (let Binders (sr.binders (sr.array (sr.get Node "vars")))
      (sj.tail-branches-node? Module (sr.get Node "body")
        (sj.analysis-bind Binders Env) TM TN First Fuel))
  "match" Module Node Env TM TN First Fuel ->
    (sj.tail-branches-cases? Module (sr.array (sr.get Node "cases"))
      Env TM TN First Fuel)
  _ _ _ _ _ _ _ _ -> false)

(define sj.tail-branches-cases?
  _ [] _ _ _ _ _ -> true
  Module [Case | More] Env TM TN First Fuel ->
    (let Binders (sr.patterns-binders (sr.array (sr.get Case "patterns")) Env)
      (and (sj.tail-branches-node? Module (sr.get Case "body")
             (sj.analysis-bind Binders Env) TM TN First Fuel)
           (sj.tail-branches-cases? Module More Env TM TN First Fuel))))

(define sj.index
  0 [X | _] -> X
  N [_ | More] -> (sj.index (- N 1) More) where (> N 0)
  _ _ -> none)

(define sj.success-requires-pair?
  Files Module Name Args Index Pair ->
    (if (or (not (number? Index)) (or (< Index 0) (>= Index (length Args))))
      false
      (if (or (not (= (sj.index Index Args) Pair))
              (or (sr.runtime-builtin? Module Name (length Args))
                  (not (sr.has-def? Files Module Name (length Args)))))
        false
        (let Def (sr.lookup-def Files Module Name (length Args))
             Env (sr.environment (sr.array (sr.get Def "params")) Args)
             Body (sr.get Def "body")
          (if (not (= (sr.get Body "kind") "match")) false
            (let Expressions (sr.array (sr.get Body "expressions"))
                 Cases (sr.array (sr.get Body "cases"))
              (and (= (sr.eval-values Expressions Env) Args)
                (and (= (length Cases) 2)
                  (let First (hd Cases)
                       Fallback (hd (tl Cases))
                       Patterns (sr.array (sr.get First "patterns"))
                       Pattern (sj.index Index Patterns)
                    (and (= (length Patterns) (length Args))
                      (and (not (= Pattern none))
                        (and (= (sr.get Pattern "kind") "tuple")
                          (and (= (length (sr.array (sr.get Pattern "elements"))) 2)
                               (= (sr.get (sr.get Fallback "body") "kind") "raise"))))))))))))))

(define sj.refinement-integers
  [] _ -> []
  [Name | More] Refinements ->
    (if (= (sr.refinement Name Refinements) integer)
      [Name | (sj.refinement-integers More Refinements)]
      (sj.refinement-integers More Refinements)))

(define sj.valid-value?
  [ev-var Name] Scope -> (element? Name Scope)
  [ev-int Digits] _ -> (and (string? Digits) (and (sr.decimal? Digits) (= Digits (sr.canonical-int Digits))))
  [ev-atom Name] _ -> (string? Name)
  [ev-bitstring Bytes "0"] _ -> (sj.literal-bytes? Bytes)
  [ev-nil] _ -> true
  [ev-cons Head Tail] Scope -> (and (sj.valid-value? Head Scope) (sj.valid-value? Tail Scope))
  [ev-tuple Values] Scope -> (sj.valid-values? Values Scope)
  [ev-map Entries] Scope -> (sj.valid-atom-map? Entries Scope [])
  [ev-function External Module Name Arity Captures] Scope ->
    (and (element? External [jtrue jfalse])
      (and (string? Module) (and (string? Name)
        (and (sr.digits? Arity) (= Arity (sr.strip-zeroes Arity))
             (sj.valid-values? Captures Scope)))))
  _ _ -> false)

\\ Certificates may describe maps with distinct literal atom keys. Keeping
\\ keys concrete rules out duplicate-key ambiguity in constructed witnesses.
(define sj.valid-atom-map?
  [] _ _ -> true
  [[[ev-atom Key] Value] | More] Scope Seen ->
    (and (string? Key)
      (and (not (element? Key Seen))
        (and (sj.valid-value? Value Scope)
             (sj.valid-atom-map? More Scope [Key | Seen]))))
  _ _ _ -> false)

(define sj.literal-bytes?
  [] -> true
  [Byte | More] ->
    (and (sj.valid-value? [ev-int Byte] [])
      (and (not (= (sn.compare-int Byte "0") lt))
        (and (= (sn.compare-int Byte "256") lt)
             (sj.literal-bytes? More))))
  _ -> false)

(define sj.valid-value-in-scope?
  [ev-var [byte-suffix Head [Byte | Bytes]]] Refinements ->
    (and (sj.literal-bytes? [Byte | Bytes])
      (and (sj.valid-value-in-scope? Head Refinements)
           (= (sr.bitstring-status Head Refinements true) yes)))
  [ev-var [byte-prefix [Byte | Bytes] Tail]] Refinements ->
    (and (sj.literal-bytes? [Byte | Bytes])
      (and (sj.valid-value-in-scope? Tail Refinements)
           (= (sr.bitstring-status Tail Refinements true) yes)))
  [ev-div Dividend Divisor] Refinements ->
    (and (sj.integer-witness? [ev-div Dividend Divisor] Refinements)
      (and (sj.valid-value-in-scope? Dividend Refinements)
           (sj.valid-value-in-scope? Divisor Refinements)))
  [ev-var [integer-tdiv Dividend Divisor]] Refinements ->
    (and (sj.integer-witness? [ev-div Dividend Divisor] Refinements)
      (and (sj.valid-value-in-scope? Dividend Refinements)
           (sj.valid-value-in-scope? Divisor Refinements)))
  [ev-var [integer-trem Dividend Divisor]] Refinements ->
    (and (sj.integer-witness? [ev-var [integer-trem Dividend Divisor]] Refinements)
      (and (sj.valid-value-in-scope? Dividend Refinements)
           (sj.valid-value-in-scope? Divisor Refinements)))
  [ev-var [integer-negation Value]] Refinements ->
    (and (sj.integer-witness? Value Refinements) (sj.valid-value-in-scope? Value Refinements))
  [ev-var [integer-product Left Right]] Refinements ->
    (and (sj.integer-witness? [ev-mul Left Right] Refinements)
      (and (sj.valid-value-in-scope? Left Refinements) (sj.valid-value-in-scope? Right Refinements)))
  [ev-neg Value] Refinements ->
    (and (sj.integer-witness? Value Refinements) (sj.valid-value-in-scope? Value Refinements))
  [ev-mul Left Right] Refinements ->
    (and (sj.integer-witness? [ev-mul Left Right] Refinements)
      (and (sj.valid-value-in-scope? Left Refinements) (sj.valid-value-in-scope? Right Refinements)))
  [ev-add Left Right] Refinements ->
    (and (sj.integer-witness? [ev-add Left Right] Refinements)
      (and (sj.valid-value-in-scope? Left Refinements) (sj.valid-value-in-scope? Right Refinements)))
  [ev-cons Head Tail] Refinements ->
    (and (sj.valid-value-in-scope? Head Refinements) (sj.valid-value-in-scope? Tail Refinements))
  [ev-tuple Values] Refinements -> (sj.valid-values-in-scope? Values Refinements)
  Value Refinements -> (sj.valid-value? Value (sj.refinement-names Refinements)))

\\ Arithmetic normalization applies only to established integer expressions.
(define sj.normalize-value
  [ev-div Dividend Divisor] Refinements ->
    (sj.normalized-numeric
      (sn.numeric "div" [(sj.normalize-value Dividend Refinements)
                          (sj.normalize-value Divisor Refinements)] Refinements))
  \\ These certificate expressions denote Erlang integers. Normalize only
  \\ after checking the operand types; retain the runtime's exact arithmetic.
  [ev-neg Value] Refinements ->
    (if (sj.integer-witness? Value Refinements)
      (sj.normalize-integer-negation (sj.normalize-value Value Refinements) Refinements)
      invalid-integer-expression)
  [ev-mul Left Right] Refinements ->
    (if (sj.integer-witness? [ev-mul Left Right] Refinements)
      (sj.normalize-integer-product (sj.normalize-summand Left Refinements)
                                    (sj.normalize-summand Right Refinements) Refinements)
      invalid-integer-expression)
  [ev-add Left Right] Refinements ->
    (if (sj.integer-witness? [ev-add Left Right] Refinements)
      (let Normal (sn.add-normal (sj.normalize-summand Left Refinements)
                                 (sj.normalize-summand Right Refinements))
        (sj.collect-offsets Normal))
      invalid-integer-expression)
  [ev-cons Head Tail] Refinements ->
    [ev-cons (sj.normalize-value Head Refinements) (sj.normalize-value Tail Refinements)]
  Value _ -> Value)

\\ Collect literals and cancel opposite terms without reordering the
\\ remaining integer summands.
(define sj.collect-offsets
  Expression ->
    (sj.collect-offsets-loop [Expression] [] "0"))

(define sj.collect-offsets-loop
  [] Terms Offset -> (sj.fold-sum Terms [ev-int Offset])
  [[ev-add Left Right] | More] Terms Offset ->
    (sj.collect-offsets-loop [Left Right | More] Terms Offset)
  [[ev-int Digits] | More] Terms Offset ->
    (sj.collect-offsets-loop More Terms (sn.add-signed Offset Digits))
  [Term | More] Terms Offset ->
    (let Removed (sj.remove-opposite Term Terms)
      (if (= Removed missing)
        (sj.collect-offsets-loop More [Term | Terms] Offset)
        (sj.collect-offsets-loop More (hd (tl Removed)) Offset))))

(define sj.remove-opposite
  _ [] -> missing
  [ev-var [integer-negation Value]] [Value | More] -> [found More]
  Value [[ev-var [integer-negation Value]] | More] -> [found More]
  Term [Head | More] ->
    (let Found (sj.remove-opposite Term More)
      (if (= Found missing) missing [found [Head | (hd (tl Found))]])))

(define sj.fold-sum
  [] Sum -> Sum
  [Term | More] [ev-int "0"] -> (sj.fold-sum More Term)
  [Term | More] Sum -> (sj.fold-sum More [ev-add Term Sum]))

(define sj.normalized-numeric
  [ok Value] -> Value
  _ -> invalid-integer-expression)

(define sj.normalize-integer-negation
  [ev-add Left Right] Refinements ->
    (sn.add-normal (sj.normalize-integer-negation Left Refinements)
                   (sj.normalize-integer-negation Right Refinements))
  Value Refinements -> (sj.normalized-numeric (sn.numeric "-" [Value] Refinements)))

(define sj.normalize-integer-product
  [ev-int "3"] Value _ -> (sn.add-normal Value (sn.add-normal Value Value))
  [ev-int "4"] Value _ -> (sn.add-normal Value (sn.add-normal Value (sn.add-normal Value Value)))
  [ev-add Count [ev-int "-4"]] Value Refinements ->
    (let Product (sj.normalized-numeric (sn.numeric "*" [Count Value] Refinements))
      (let Neg (sj.normalize-integer-negation Value Refinements)
        (sn.add-normal Product (sn.add-normal Neg (sn.add-normal Neg (sn.add-normal Neg Neg))))))
  Left Right Refinements ->
    (sj.normalized-numeric (sn.numeric "*" [Left Right] Refinements)))

(define sj.normalize-fact
  \\ Normalizing a proved fact permits evaluator lookup after expression
  \\ substitution; it does not introduce an unproved return fact.
  [returns Module Name Args Value] Refinements ->
    [returns Module Name (sj.normalize-values Args Refinements) (sj.normalize-value Value Refinements)])

(define sj.add-normalized-fact
  Fact Refinements Facts ->
    (let Normalized (sj.normalize-fact Fact Refinements)
      (if (or (= Fact Normalized) (sj.occurs? invalid-integer-expression Normalized))
        [Fact | Facts]
        [Normalized Fact | Facts])))

(define sj.normalize-summand
  [ev-var Name] Refinements ->
    (sj.normalize-singleton Name (sn.integer-singleton Name Refinements))
  Value Refinements -> (sj.normalize-value Value Refinements))

(define sj.normalize-singleton
  _ [integer-value Value] -> [ev-int Value]
  Name _ -> [ev-var Name])

(define sj.different-integer-return?
  [ok [ev-int Actual]] Expected -> (not (= (sn.compare-int Actual Expected) eq))
  _ _ -> false)

(define sj.normalize-values
  [] _ -> []
  [Value | More] Refinements ->
    [(sj.normalize-value Value Refinements) | (sj.normalize-values More Refinements)])

(define sj.normalized-hypothesis?
  _ _ _ _ _ [] -> false
  Module Name Args Value Refinements [[returns Module Name FromArgs FromValue] | More] ->
    (or (and (sj.valid-values-in-scope? FromArgs Refinements)
           (and (sj.valid-value-in-scope? FromValue Refinements)
             (let NormalArgs (sj.normalize-values Args Refinements)
                  NormalValue (sj.normalize-value Value Refinements)
               (and (not (sj.occurs? invalid-integer-expression [NormalArgs NormalValue]))
                 (and (= NormalArgs (sj.normalize-values FromArgs Refinements))
                      (= NormalValue (sj.normalize-value FromValue Refinements)))))))
        (sj.normalized-hypothesis? Module Name Args Value Refinements More))
  Module Name Args Value Refinements [_ | More] ->
    (sj.normalized-hypothesis? Module Name Args Value Refinements More))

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
  Files Proposition Scope -> (sj.valid-proposition-typed? Files Proposition Scope []))

(define sj.valid-proposition-value?
  [ev-var [integer-negation Value]] Scope Integers ->
    (and (sj.integer-witness? Value (sj.integer-bindings Integers))
         (sj.valid-proposition-value? Value Scope Integers))
  [ev-var [integer-product Left Right]] Scope Integers ->
    (and (sj.integer-witness? [ev-mul Left Right] (sj.integer-bindings Integers))
      (and (sj.valid-proposition-value? Left Scope Integers)
           (sj.valid-proposition-value? Right Scope Integers)))
  [ev-neg Value] Scope Integers ->
    (and (sj.integer-witness? Value (sj.integer-bindings Integers))
         (sj.valid-proposition-value? Value Scope Integers))
  [ev-mul Left Right] Scope Integers ->
    (and (sj.integer-witness? [ev-mul Left Right] (sj.integer-bindings Integers))
      (and (sj.valid-proposition-value? Left Scope Integers)
           (sj.valid-proposition-value? Right Scope Integers)))
  [ev-add Left Right] Scope Integers ->
    (and (sj.integer-witness? [ev-add Left Right] (sj.integer-bindings Integers))
      (and (sj.valid-proposition-value? Left Scope Integers)
           (sj.valid-proposition-value? Right Scope Integers)))
  [ev-cons Head Tail] Scope Integers ->
    (and (sj.valid-proposition-value? Head Scope Integers)
         (sj.valid-proposition-value? Tail Scope Integers))
  Value Scope _ -> (sj.valid-value? Value Scope))

(define sj.integer-bindings
  [] -> []
  [Name | More] -> [[Name integer] | (sj.integer-bindings More)])

(define sj.valid-proposition-values?
  [] _ _ -> true
  [Value | More] Scope Integers ->
    (and (sj.valid-proposition-value? Value Scope Integers)
         (sj.valid-proposition-values? More Scope Integers))
  _ _ _ -> false)

(define sj.valid-proposition-typed?
  Files [returns Module Name Args Value] Scope Integers ->
    (and (sj.known-call? Files Module Name Args)
      (and (sj.valid-proposition-values? Args Scope Integers)
           (sj.valid-proposition-value? Value Scope Integers)))
  Files [implies A B] Scope Integers ->
    (and (sj.valid-proposition-typed? Files A Scope Integers) (sj.valid-proposition-typed? Files B Scope Integers))
  Files [and A B] Scope Integers ->
    (and (sj.valid-proposition-typed? Files A Scope Integers) (sj.valid-proposition-typed? Files B Scope Integers))
  Files [forall Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] Integers)))
  Files [forall-integer Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] [Name | Integers])))
  Files [exists Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] Integers)))
  Files [exists-integer Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] [Name | Integers])))
  Files [exists-nonnegative-integer Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] [Name | Integers])))
  Files [forall-nonnegative-integer Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] [Name | Integers])))
  Files [forall-nonpositive-integer Name Body] Scope Integers ->
    (and (sj.name? Name) (and (not (element? Name Scope)) (sj.valid-proposition-typed? Files Body [Name | Scope] [Name | Integers])))
  _ _ _ _ -> false)

(define sj.allowed-call-checked?
  Files Module Name Args Allowed Refinements ->
    (or (sj.allowed-call? Module Name Args Allowed)
      (and (or (element? validated-calls Allowed)
               (or (element? [checked-pure Module Name (length Args)] Allowed)
                   (element? [checked-dispatch Module Name (length Args)] Allowed)))
        (and (sj.known-call? Files Module Name Args)
          (sj.valid-values-in-scope? Args Refinements)))))

(define sj.allowed-return?
  Files Module Name Args Value Allowed Refinements ->
    (or (element? [returns Module Name Args Value] Allowed)
      (and (or (element? validated-calls Allowed)
               (or (element? [checked-pure Module Name (length Args)] Allowed)
                   (element? [checked-dispatch Module Name (length Args)] Allowed)))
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
  [ev-var [integer-tdiv Dividend Divisor]] Refinements ->
    (sj.integer-witness? [ev-div Dividend Divisor] Refinements)
  [ev-var [integer-trem Dividend Divisor]] Refinements ->
    (and (sj.integer-witness? Dividend Refinements)
      (and (sj.integer-witness? Divisor Refinements)
        (or (= (sn.integer-expression-cut (sj.normalize-value Divisor Refinements) "1" Refinements) at-least)
            (= (sn.integer-expression-cut (sj.normalize-value Divisor Refinements) "0" Refinements) below))))
  [ev-div Dividend Divisor] Refinements ->
    (and (sj.integer-witness? Dividend Refinements)
      (and (sj.integer-witness? Divisor Refinements)
        (or (= (sn.integer-expression-cut (sj.normalize-value Divisor Refinements) "1" Refinements) at-least)
            (= (sn.integer-expression-cut (sj.normalize-value Divisor Refinements) "0" Refinements) below))))
  [ev-int Digits] _ ->
    (and (string? Digits)
      (and (sr.decimal? Digits) (= Digits (sr.canonical-int Digits))))
  [ev-var [integer-negation Value]] Refinements -> (sj.integer-witness? Value Refinements)
  [ev-var [integer-product Left Right]] Refinements ->
    (and (sj.integer-witness? Left Refinements) (sj.integer-witness? Right Refinements))
  [ev-var Name] Refinements -> (= (sr.refinement Name Refinements) integer)
  [ev-neg Value] Refinements -> (sj.integer-witness? Value Refinements)
  [ev-mul Left Right] Refinements ->
    (and (sj.integer-witness? Left Refinements) (sj.integer-witness? Right Refinements))
  [ev-add Left Right] Refinements ->
    (and (sj.integer-witness? Left Refinements) (sj.integer-witness? Right Refinements))
  _ _ -> false)

(define sj.nonnegative-integer-witness?
  [ev-div Dividend Divisor] Refinements ->
    (and (sj.integer-witness? [ev-div Dividend Divisor] Refinements)
         (= (sn.integer-expression-cut
              (sj.normalize-value [ev-div Dividend Divisor] Refinements) "0" Refinements) at-least))
  [ev-int Digits] _ ->
    (and (string? Digits)
      (and (sr.decimal? Digits)
        (and (= Digits (sr.canonical-int Digits))
          (not (= (sn.compare-int Digits "0") lt)))))
  [ev-var [integer-negation Value]] Refinements ->
    (and (sj.integer-witness? Value Refinements)
      (= (sn.integer-expression-cut Value "1" Refinements) below))
  [ev-var Name] Refinements ->
    (and (= (sr.integer-status [ev-var Name] Refinements) yes)
      (or (= (sr.refinement Name Refinements) nonnegative-integer)
        (= (sn.integer-cut Name "0" Refinements) at-least)))
  [ev-add [ev-var Name] [ev-int Negative]] Refinements ->
    \\ This pattern also matches nonnegative offsets, before the generic add case.
    (if (sj.negative-decimal? Negative)
      (and (sj.integer-witness? [ev-var Name] Refinements)
        (let Amount (sn.negate Negative)
          (and (not (= Amount "0"))
            (= (sn.integer-cut Name Amount Refinements) at-least))))
      (and (sj.nonnegative-integer-witness? [ev-var Name] Refinements)
           (sj.nonnegative-integer-witness? [ev-int Negative] Refinements)))
  [ev-add Left Right] Refinements ->
    (if (and (sj.nonnegative-integer-witness? Left Refinements)
             (sj.nonnegative-integer-witness? Right Refinements)) true
      (let Value (sn.add-normal Left Right)
        (if (= Value [ev-add Left Right])
          (and (sj.integer-witness? Value Refinements)
            (= (sn.integer-expression-cut (sj.normalize-value Value Refinements) "0" Refinements) at-least))
          (sj.nonnegative-integer-witness? Value Refinements))))
  [ev-mul Left Right] Refinements ->
    (and (sj.integer-witness? [ev-mul Left Right] Refinements)
      (= (sn.integer-expression-cut (sj.normalize-value [ev-mul Left Right] Refinements) "0" Refinements) at-least))
  _ _ -> false)

(define sj.positive-decimal?
  Value ->
    (and (string? Value)
      (and (sr.decimal? Value)
        (and (= Value (sr.canonical-int Value)) (= (sn.compare-int Value "0") gt)))))

(define sj.nonpositive-integer-witness?
  [ev-int Digits] _ ->
    (and (sj.integer-witness? [ev-int Digits] [])
      (not (= (sn.compare-int Digits "0") gt)))
  [ev-var Name] Refinements ->
    (and (= (sr.integer-status [ev-var Name] Refinements) yes)
      (= (sn.integer-cut Name "1" Refinements) below))
  [ev-add [ev-var Name] [ev-int Amount]] Refinements ->
    (and (sj.integer-witness? [ev-int Amount] [])
      (and (sj.integer-witness? [ev-var Name] Refinements)
        (= (sn.integer-cut Name (sn.add-signed "1" (sn.negate Amount)) Refinements) below)))
  [ev-add Left Right] Refinements ->
    (let Value (sn.add-normal Left Right)
      (if (= Value [ev-add Left Right]) false
        (sj.nonpositive-integer-witness? Value Refinements)))
  _ _ -> false)

(define sj.eliminate-universals?
  [forall-nonpositive-integer Name Body] [Value | More] Refinements Goal ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonpositive-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (sj.eliminate-universals? (sj.substitute Name Value Body) More Refinements Goal))))
  [forall-nonnegative-integer Name Body] [Value | More] Refinements Goal ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.nonnegative-integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (sj.eliminate-universals? (sj.substitute Name Value Body) More Refinements Goal))))
  [forall-integer Name Body] [Value | More] Refinements Goal ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.integer-witness? Value Refinements)
        (and (sj.capture-free? Name Value Body)
          (sj.eliminate-universals? (sj.substitute Name Value Body) More Refinements Goal))))
  [forall Name Body] [Value | More] Refinements Goal ->
    (and (sj.valid-value-in-scope? Value Refinements)
      (and (sj.capture-free? Name Value Body)
        (sj.eliminate-universals? (sj.substitute Name Value Body) More Refinements Goal)))
  Proposition [] Refinements Goal ->
    (or (= Proposition Goal) (sj.normalize-final-proposition? Proposition Refinements Goal))
  _ _ _ _ -> false)

(define sj.normalize-final-proposition?
  [returns Module Name Args Value] Refinements Goal ->
    (and (sj.valid-values-in-scope? Args Refinements)
      (and (sj.valid-value-in-scope? Value Refinements)
        (= [returns Module Name (sj.normalize-values Args Refinements)
                    (sj.normalize-value Value Refinements)] Goal)))
  _ _ _ -> false)

\\ The only induction hypothesis is the internally installed one. A witness
\\ must be the current induction variable minus a positive decimal amount, and
\\ the current refinement must prove that amount is within the index's range.
(define sj.induction-hypothesis?
  Fresh Negative Goal Refinements Context ->
    (and (sj.negative-decimal? Negative)
      (and (= (sr.integer-status [ev-var Fresh] Refinements) yes)
        (and (= (sn.integer-cut Fresh (sn.negate Negative) Refinements) at-least)
          (sj.induction-hypothesis-context? Fresh Negative Goal Context)))))

(define sj.positive-pair-induction?
  Left Right Goal Refinements [[positive-pair-hypothesis X Y A B Body] | More] ->
    (let Xv [ev-var X] Yv [ev-var Y]
      (let XminusY [ev-add Xv [ev-var [integer-negation Yv]]]
        (let YminusX [ev-add Yv [ev-var [integer-negation Xv]]]
          (if (and (and (and (sj.integer-witness? Xv Refinements)
                             (sj.integer-witness? Yv Refinements))
                        (and (= (sn.integer-cut X "1" Refinements) at-least)
                             (= (sn.integer-cut Y "1" Refinements) at-least)))
                   (or (and (= Left XminusY)
                            (and (= Right Yv) (= (sn.integer-relation Y X Refinements) below)))
                       (and (= Left Xv)
                            (and (= Right YminusX) (= (sn.integer-relation X Y Refinements) below)))))
            (and (sj.capture-free? A Left Body)
              (and (sj.capture-free? B Right Body)
                (= Goal (sj.substitute B Right (sj.substitute A Left Body)))))
            (sj.positive-pair-induction? Left Right Goal Refinements More)))))
  Left Right Goal Refinements [_ | More] ->
    (sj.positive-pair-induction? Left Right Goal Refinements More)
  _ _ _ _ [] -> false)

(define sj.combined-induction-hypothesis?
  Fresh Negative Sum Goal Refinements Context ->
    (and (sj.negative-decimal? Negative)
      (and (= (sr.integer-status [ev-var Fresh] Refinements) yes)
        (and (= (sn.integer-cut Fresh (sn.negate Negative) Refinements) at-least)
          (sj.combined-induction-context? Fresh Sum Goal Context)))))

(define sj.combined-induction-context?
  Fresh Sum Goal [[induction-hypothesis Fresh Name Body] | _] ->
    (and (sj.capture-free? Name Sum Body)
         (= Goal (sj.substitute Name Sum Body)))
  Fresh Sum Goal [_ | More] ->
    (sj.combined-induction-context? Fresh Sum Goal More)
  _ _ _ [] -> false)

(define sj.induction-hypothesis-context?
  Fresh Negative Goal [[induction-hypothesis Fresh Name Body] | _] ->
    (let Value [ev-add [ev-var Fresh] [ev-int Negative]]
      (and (sj.capture-free? Name Value Body)
        (= Goal (sj.substitute Name Value Body))))
  Fresh Negative Goal [_ | More] ->
    (sj.induction-hypothesis-context? Fresh Negative Goal More)
  _ _ _ [] -> false)

(define sj.induction-hypothesis-index?
  Name Body [ev-add [ev-var Fresh] [ev-int Negative]] Refinements
    [[induction-hypothesis Fresh Name Body] | _] ->
    (and (sj.negative-decimal? Negative)
      (let Amount (sn.negate Negative)
        (and (not (= Amount "0"))
          (= (sn.integer-cut Fresh Amount Refinements) at-least))))
  Name Body Value Refinements [_ | More] ->
    (sj.induction-hypothesis-index? Name Body Value Refinements More)
  _ _ _ _ [] -> false)

(define sj.strong-induction-hypothesis?
  Fresh Negative Goal Refinements Context ->
    (and (sj.negative-decimal? Negative)
      (let Amount (sn.negate Negative)
        (and (sj.nonnegative-integer-witness? [ev-add [ev-var Fresh] [ev-int Negative]] Refinements)
          (sj.strong-induction-hypothesis-context? Fresh Amount Goal Context)))))

(define sj.strong-induction-hypothesis-context?
  Fresh Amount Goal [[strong-induction-hypothesis Fresh Name Body] | _] ->
    (let Value [ev-add [ev-var Fresh] [ev-int (sn.negate Amount)]]
      (and (sj.capture-free? Name Value Body)
        (= Goal (sj.substitute Name Value Body))))
  Fresh Amount Goal [_ | More] ->
    (sj.strong-induction-hypothesis-context? Fresh Amount Goal More)
  _ _ _ [] -> false)

(define sj.negative-induction-hypothesis?
  Fresh Amount Goal Refinements Context ->
    (and (sj.positive-decimal? Amount)
      (and (sj.nonpositive-integer-witness? [ev-add [ev-var Fresh] [ev-int Amount]] Refinements)
        (sj.negative-induction-hypothesis-context? Fresh Amount Goal Context))))

(define sj.negative-induction-hypothesis-context?
  Fresh Amount Goal [[negative-induction-hypothesis Fresh Name Body] | _] ->
    (let Value [ev-add [ev-var Fresh] [ev-int Amount]]
      (and (sj.capture-free? Name Value Body)
        (= Goal (sj.substitute Name Value Body))))
  Fresh Amount Goal [_ | More] ->
    (sj.negative-induction-hypothesis-context? Fresh Amount Goal More)
  _ _ _ [] -> false)

(define sj.negative-induction-hypothesis-index?
  Name Body [ev-add [ev-var Fresh] [ev-int Amount]] Refinements
    [[negative-induction-hypothesis Fresh Name Body] | _] ->
    (and (sj.positive-decimal? Amount)
      (sj.nonpositive-integer-witness? [ev-add [ev-var Fresh] [ev-int Amount]] Refinements))
  Name Body Value Refinements [_ | More] ->
    (sj.negative-induction-hypothesis-index? Name Body Value Refinements More)
  _ _ _ _ [] -> false)

(define sj.negative-decimal?
  Value ->
    (and (string? Value)
      (and (sr.decimal? Value)
        (and (= Value (sr.canonical-int Value)) (= (sn.compare-int Value "0") lt)))))

(define sj.integer-success?
  [ok Value] Refinements -> (sj.integer-witness? Value Refinements)
  _ _ -> false)

(define sj.capture-free?
  Name _ [positive-pair-hypothesis _ _ Name _ _] -> true
  Name _ [positive-pair-hypothesis _ _ _ Name _] -> true
  Name Value [positive-pair-hypothesis _ _ A B Body] ->
    (and (not (sj.occurs? A Value))
      (and (not (sj.occurs? B Value)) (sj.capture-free? Name Value Body)))
  Name _ [strong-induction-hypothesis _ Name _] -> true
  Name Value [strong-induction-hypothesis _ Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [induction-hypothesis _ Name _] -> true
  Name Value [induction-hypothesis _ Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [negative-induction-hypothesis _ Name _] -> true
  Name Value [negative-induction-hypothesis _ Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [forall-integer Name _] -> true
  Name Value [forall-integer Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [forall-nonnegative-integer Name _] -> true
  Name Value [forall-nonnegative-integer Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [forall-nonpositive-integer Name _] -> true
  Name Value [forall-nonpositive-integer Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [forall Name _] -> true
  Name Value [forall Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [exists-integer Name _] -> true
  Name Value [exists-integer Binder Body] ->
    (and (not (sj.occurs? Binder Value)) (sj.capture-free? Name Value Body))
  Name _ [exists-nonnegative-integer Name _] -> true
  Name Value [exists-nonnegative-integer Binder Body] ->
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
  Name _ [positive-pair-hypothesis X Y Name B Body] ->
    [positive-pair-hypothesis X Y Name B Body]
  Name _ [positive-pair-hypothesis X Y A Name Body] ->
    [positive-pair-hypothesis X Y A Name Body]
  Name Value [positive-pair-hypothesis X Y A B Body] ->
    [positive-pair-hypothesis X Y A B (sj.substitute Name Value Body)]
  Name _ [strong-induction-hypothesis Fresh Name Body] ->
    [strong-induction-hypothesis Fresh Name Body]
  Name Value [strong-induction-hypothesis Fresh Binder Body] ->
    [strong-induction-hypothesis Fresh Binder (sj.substitute Name Value Body)]
  Name _ [induction-hypothesis Fresh Name Body] ->
    [induction-hypothesis Fresh Name Body]
  Name Value [induction-hypothesis Fresh Binder Body] ->
    [induction-hypothesis Fresh Binder (sj.substitute Name Value Body)]
  Name _ [negative-induction-hypothesis Fresh Name Body] ->
    [negative-induction-hypothesis Fresh Name Body]
  Name Value [negative-induction-hypothesis Fresh Binder Body] ->
    [negative-induction-hypothesis Fresh Binder (sj.substitute Name Value Body)]
  Name _ [forall-integer Name Body] -> [forall-integer Name Body]
  Name Value [forall-integer Binder Body] -> [forall-integer Binder (sj.substitute Name Value Body)]
  Name _ [forall-nonnegative-integer Name Body] -> [forall-nonnegative-integer Name Body]
  Name Value [forall-nonnegative-integer Binder Body] ->
    [forall-nonnegative-integer Binder (sj.substitute Name Value Body)]
  Name _ [forall-nonpositive-integer Name Body] -> [forall-nonpositive-integer Name Body]
  Name Value [forall-nonpositive-integer Binder Body] ->
    [forall-nonpositive-integer Binder (sj.substitute Name Value Body)]
  Name _ [forall Name Body] -> [forall Name Body]
  Name Value [forall Binder Body] -> [forall Binder (sj.substitute Name Value Body)]
  Name _ [exists-integer Name Body] -> [exists-integer Name Body]
  Name Value [exists-integer Binder Body] ->
    [exists-integer Binder (sj.substitute Name Value Body)]
  Name _ [exists-nonnegative-integer Name Body] -> [exists-nonnegative-integer Name Body]
  Name Value [exists-nonnegative-integer Binder Body] ->
    [exists-nonnegative-integer Binder (sj.substitute Name Value Body)]
  Name _ [exists Name Body] -> [exists Name Body]
  Name Value [exists Binder Body] ->
    [exists Binder (sj.substitute Name Value Body)]
  Name Value [First | Rest] ->
    [(sj.substitute Name Value First) | (sj.substitute Name Value Rest)]
  _ _ Other -> Other)

(define sj.occurs?
  Name Name -> true
  Name [ev-var Name] -> true
  Name [forall-integer Name _] -> true
  Name [forall-nonnegative-integer Name _] -> true
  Name [forall-nonpositive-integer Name _] -> true
  Name [forall Name _] -> true
  Name [exists Name _] -> true
  Name [exists-integer Name _] -> true
  Name [exists-nonnegative-integer Name _] -> true
  Name [First | Rest] -> (or (sj.occurs? Name First) (sj.occurs? Name Rest))
  _ _ -> false)

(define sj.return?
  [returns Module Name Args _] ->
    (and (string? Module) (and (string? Name) (sj.list? Args)))
  _ -> false)

\\ A proven exact member premise over a finite list of function terms covers
\\ every matching callback. The target set must belong to the validated table.
(define sj.member-list
  Callback [[returns "Erlang.lists" "member"
              [[ev-var Callback] List] [ev-atom "true"]] | _] -> List
  Callback [_ | More] -> (sj.member-list Callback More)
  _ [] -> missing)
(define sj.member-candidate?
  Files [ev-function External Module Name Arity []] _ ->
    \\ The apply-map proof only admits local functions selected from the
    \\ validated program table. External functions are not dispatchable by
    \\ that table, even if a same-named entry happens to exist.
    (and (= External jfalse)
      (and (string? Module)
        (and (string? Name)
          (and (sr.digits? Arity)
            (and (= Arity (sr.strip-zeroes Arity))
            (let Entry (st.find-fun-entry Module Name Arity Files)
              (and (not (= Entry missing))
                   (= (sr.array (sr.get Entry "captures")) []))))))))
  _ _ _ -> false)
(define sj.member-candidates
  Files Callback Facts Scope ->
    (let List (sj.member-list Callback Facts)
      (if (= List missing) missing (sj.member-candidate-list Files List Scope))))
(define sj.member-candidate-list
  _ [ev-nil] _ -> []
  Files [ev-cons Candidate Rest] Scope ->
    (if (sj.member-candidate? Files Candidate Scope)
      (let More (sj.member-candidate-list Files Rest Scope)
        (if (= More missing) missing [Candidate | More]))
      missing)
  _ _ _ -> missing)
(define sj.member-case-branches
  _ _ _ _ _ _ _ [] [] -> true
  Files Allowed Refinements Context Facts Goal Callback
    [Candidate | MoreCandidates] [Proof | MoreProofs] ->
    (and (sj.derive-scoped Files Allowed Refinements
            (sj.substitute Callback Candidate Context)
            (sj.substitute Callback Candidate Facts)
            (sj.substitute Callback Candidate Goal) Proof)
         (sj.member-case-branches Files Allowed Refinements Context Facts Goal Callback
           MoreCandidates MoreProofs))
  _ _ _ _ _ _ _ _ _ -> false)
(define sj.member-cases
  Files Allowed Refinements Context Facts Goal Callback Proofs ->
    \\ The context contains checked with-fact premises; evaluator-derived
    \\ facts are also included after their derivations are checked.
    (let Candidates (sj.member-candidates Files Callback (append Context Facts) Refinements)
      (and (not (= Candidates missing))
        (and (<= (length Candidates) 16)
          (and (= (length Candidates) (length Proofs))
            (sj.member-case-branches Files Allowed Refinements Context Facts Goal Callback
              Candidates Proofs))))))

(define sj.var-node?
  Node Name -> (and (= (sr.get Node "kind") "var") (= (sr.binder Node) Name)))
(define sj.return-atom?
  Node Name ->
    (and (= (sr.get Node "kind") "return")
      (let Values (sr.array (sr.get Node "values"))
        (and (= (length Values) 1)
             (and (= (sr.get (hd Values) "kind") "atom")
                  (= (sr.get (hd Values) "value") Name))))))
(define sj.simple-list-predicate?
  Files Module Name ->
    (let Definition (sr.lookup-def Files Module Name 1)
         Body (sr.get Definition "body")
         Expressions (sr.array (sr.get Body "expressions"))
         Cases (sr.array (sr.get Body "cases"))
      (and (= (sr.get Body "kind") "match")
        (and (= (length Expressions) 1)
          (and (sj.var-node? (hd Expressions) (sr.binder (hd (sr.array (sr.get Definition "params")))))
            (and (= (length Cases) 3)
              (and (sj.list-predicate-nil-case? (hd Cases))
                (and (sj.list-predicate-cons-case? (hd (tl Cases)) Name)
                     (sj.list-predicate-other-case? (hd (tl (tl Cases))))))))))))
(define sj.list-predicate-nil-case?
  Case ->
    (let Patterns (sr.array (sr.get Case "patterns"))
         Body (sr.get Case "body")
      (and (= (sr.get-or Case "guard" missing) missing)
        (and (= (length Patterns) 1)
        (and (= (sr.get (hd Patterns) "kind") "nil")
             (sj.return-atom? Body "true"))))))
(define sj.list-predicate-cons-case?
  Case Name ->
    (let Patterns (sr.array (sr.get Case "patterns"))
         Pattern (hd Patterns)
         Head (sr.get Pattern "head")
         Tail (sr.get Pattern "tail")
         Body (sr.get Case "body")
         Args (sr.array (sr.get Body "args"))
      (and (= (sr.get-or Case "guard" missing) missing)
        (and (= (length Patterns) 1)
        (and (= (sr.get Pattern "kind") "cons")
          (and (= (sr.get Head "kind") "var")
            (and (= (sr.get Tail "kind") "var")
              (and (= (sr.get Body "kind") "local_call")
                (and (= (sr.get Body "name") Name)
                  (and (= (length Args) 1) (sj.var-node? (hd Args) (sr.binder Tail))))))))))))
(define sj.list-predicate-other-case?
  Case ->
    (let Patterns (sr.array (sr.get Case "patterns"))
      (and (= (sr.get-or Case "guard" missing) missing)
       (and (= (length Patterns) 1)
        (and (= (sr.get (hd Patterns) "kind") "var")
             (sj.return-atom? (sr.get Case "body") "false"))))))
(define sj.has-list-cons-true?
  Module Name Tail [[returns Module Name [[ev-cons _ Tail]] [ev-atom "true"]] | _] -> true
  Module Name Tail [_ | More] -> (sj.has-list-cons-true? Module Name Tail More)
  _ _ _ [] -> false)

\\ A direct same-module call with exactly the original variables forwards
\\ successful returns unchanged. No evaluation of extra expressions occurs.
(define sj.cons-value?
  [ev-cons _ _] -> true
  _ -> false)

(define sj.equal-length-guard?
  Files Module Name ->
    (if (and (not (sr.runtime-builtin? Module Name 2))
             (sr.has-def? Files Module Name 2))
      (let Definition (sr.lookup-def Files Module Name 2)
           Params (sj.guard-array (sj.guard-get Definition "params"))
           Body (sj.guard-get Definition "body")
        (and (= (sr.get-or Definition "purity" missing) "pure")
          (and (= (length Params) 2)
            (and (= (sj.guard-get Body "kind") "andalso")
              (sj.equal-length-chain? (sj.guard-get Body "right") (hd Params) (hd (tl Params)))))))
      false))

(define sj.equal-length-chain?
  First LeftParam RightParam ->
    (if (= (sj.guard-get First "kind") "bind")
      (let FirstVars (sj.guard-array (sj.guard-get First "vars"))
           FirstCall (sj.guard-get First "computation")
           Second (sj.guard-get First "body")
        (if (and (= (length FirstVars) 1) (= (sj.guard-get Second "kind") "bind"))
          (let SecondVars (sj.guard-array (sj.guard-get Second "vars"))
               SecondCall (sj.guard-get Second "computation")
               Equality (sj.guard-get Second "body")
            (if (= (length SecondVars) 1)
              (let FirstName (sj.guard-var-name (hd FirstVars))
                   SecondName (sj.guard-var-name (hd SecondVars))
                   LeftName (sj.guard-var-name LeftParam)
                   RightName (sj.guard-var-name RightParam)
                   EqualArgs (sj.guard-array (sj.guard-get Equality "args"))
                (and (not (element? missing [FirstName SecondName LeftName RightName]))
                  (and (not (= LeftName RightName))
                  (and (not (= FirstName SecondName))
                    (and (not (element? FirstName [LeftName RightName]))
                      (and (not (element? SecondName [LeftName RightName]))
                        (and (sj.exact-length-call? FirstCall LeftParam)
                          (and (sj.exact-length-call? SecondCall RightParam)
                            (and (= (sj.guard-get Equality "kind") "remote_call")
                              (and (= (sj.guard-get Equality "module") "Erlang.erlang")
                                (and (= (sj.guard-get Equality "name") "=:=")
                                  (and (= (length EqualArgs) 2)
                                    (and (= (sj.guard-var-name (hd EqualArgs)) FirstName)
                                         (= (sj.guard-var-name (hd (tl EqualArgs))) SecondName))))))))))))))
              false))
          false))
      false))

(define sj.exact-length-call?
  Node Param ->
    (let Args (sj.guard-array (sj.guard-get Node "args"))
      (and (= (sj.guard-get Node "kind") "remote_call")
        (and (= (sj.guard-get Node "module") "Erlang.erlang")
          (and (= (sj.guard-get Node "name") "length")
            (and (= (length Args) 1)
              (= (sj.guard-var-name (hd Args)) (sj.guard-var-name Param))))))))

(define sj.guard-get
  [jo Entries] Key -> (sr.entry Key Entries missing)
  _ _ -> missing)
(define sj.guard-array
  [ja Items] -> (if (sj.list? Items) Items [])
  _ -> [])
(define sj.guard-var-name
  Node ->
    (if (= (sj.guard-get Node "kind") "var")
      (sj.guard-valid-var-name (sj.guard-get Node "name"))
      missing))
(define sj.guard-valid-var-name
  [ji Digits] ->
    (if (and (string? Digits)
          (and (not (= Digits ""))
            (and (sr.digits? Digits) (= Digits (sr.canonical-int Digits)))))
      [ji Digits] missing)
  Name -> (if (and (string? Name) (not (= Name ""))) Name missing))

(define sj.local-forward?
  Files Module Source Target Arity ->
    (if (and (not (sr.runtime-builtin? Module Source Arity))
          (and (not (sr.runtime-builtin? Module Target Arity))
            (and (sr.has-def? Files Module Source Arity)
                 (sr.has-def? Files Module Target Arity))))
      (let Definition (sr.lookup-def Files Module Source Arity)
           TargetDefinition (sr.lookup-def Files Module Target Arity)
           Params (sr.array (sr.get Definition "params"))
           Body (sr.get Definition "body")
           Args (sr.array (sr.get-or Body "args" [ja []]))
        (and (= (sr.get-or Definition "purity" missing) "pure")
          (and (= (sr.get-or TargetDefinition "purity" missing) "pure")
            (and (= (sr.get Body "kind") "local_call")
              (and (= (sr.get Body "name") Target)
                (and (= (length Params) Arity) (sj.forward-params? Params Args)))))))
      false))

(define sj.forward-params?
  [] [] -> true
  [Param | Params] [Arg | Args] ->
    (and (= (sr.get Param "kind") "var")
      (and (sj.var-node? Arg (sr.binder Param)) (sj.forward-params? Params Args)))
  _ _ -> false)

\\ Exact translated pair-list control flow: [] returns true, a cons with a
\\ two-variable tuple head tail-calls the same predicate on its tail, and all
\\ other inputs return false. No guards or alternative continuations.
(define sj.pair-list-predicate?
  Files Module Name ->
    (if (sr.has-def? Files Module Name 1)
      (let Definition (sr.lookup-def Files Module Name 1)
           Body (sr.get Definition "body")
           Expressions (sr.array (sr.get Body "expressions"))
           Cases (sr.array (sr.get Body "cases"))
           Params (sr.array (sr.get Definition "params"))
        (and (= (sr.get Body "kind") "match")
          (and (= (length Params) 1)
            (and (= (length Expressions) 1)
              (and (sj.var-node? (hd Expressions) (sr.binder (hd Params)))
                (and (= (length Cases) 3)
                  (and (sj.list-predicate-nil-case? (hd Cases))
                    (and (sj.pair-list-predicate-cons-case? (hd (tl Cases)) Name)
                         (sj.list-predicate-other-case? (hd (tl (tl Cases))))))))))))
      false))

(define sj.pair-list-predicate-cons-case?
  Case Name ->
    (let Patterns (sr.array (sr.get Case "patterns"))
      (if (= (length Patterns) 1)
        (let Pattern (hd Patterns)
             Head (sr.get Pattern "head")
             Tail (sr.get Pattern "tail")
             Elements (sr.array (sr.get-or Head "elements" [ja []]))
             Body (sr.get Case "body")
             Args (sr.array (sr.get-or Body "args" [ja []]))
          (and (= (sr.get-or Case "guard" missing) missing)
            (and (= (sr.get Pattern "kind") "cons")
              (and (= (sr.get Head "kind") "tuple")
                (and (= (length Elements) 2)
                  (and (= (sr.get (hd Elements) "kind") "var")
                    (and (= (sr.get (hd (tl Elements)) "kind") "var")
                      (and (= (sr.get Tail "kind") "var")
                        (and (= (sr.get Body "kind") "local_call")
                          (and (= (sr.get Body "name") Name)
                            (and (= (length Args) 1)
                                 (sj.var-node? (hd Args) (sr.binder Tail)))))))))))))
        false)))

(define sj.has-pair-list-cons-true?
  Module Name Tail
    [[returns Module Name [[ev-cons [ev-tuple [_ _]] [ev-var Tail]]] [ev-atom "true"]] | _] -> true
  Module Name Tail [_ | More] -> (sj.has-pair-list-cons-true? Module Name Tail More)
  _ _ _ [] -> false)

\\ The empty context is essential: callers cannot inject an unproved fact.
(define sj.check
  Files Allowed Goal Proof ->
    (and (sj.proposition? Goal) (sj.derive Files Allowed [] Goal Proof)))

\\ Only the kernel constructs this context, from structural induction.
\\ Explanation trace (opt-in through *lynx-explain*): failed goals are buffered
\\ per law and printed to stderr only if that law is rejected.
(define sj.explaining?
  -> (and (bound? *lynx-explain*) (value *lynx-explain*)))

(define sj.explain-reset
  -> (if (sj.explaining?) (set *lynx-explain-log* []) true))

(define sj.explain-event
  Line -> (set *lynx-explain-log* (append (value *lynx-explain-log*) [Line])))

(define sj.check-context
  Files Allowed Refinements Context Goal Proof ->
    (let Result (and (sj.proposition? Goal)
                  (sj.derive-scoped Files Allowed Refinements Context [] Goal Proof))
         Logged (if (and (not Result) (sj.explaining?))
                  (sj.explain-event (make-string "goal-failed goal=~A proof=~A refinements=~A context=~A" Goal Proof Refinements Context))
                  true)
      Result))
