module

public meta import LynxTest.ProofAudit
import Lynx.Shen.ScopedReturnFacts

namespace LynxTest.ShenScopedReturnFacts

open Lynx
open Lynx.Shen
open Lynx.Shen.ScopedReturnFacts

private def structuralValues : List StructuralValue → StructuralValues
  | [] => .nil
  | value :: rest => .cons value (structuralValues rest)

private def sharedStructuralValuation : Nat → Term
  | 0 => .atom "tail"
  | _ => .integer 0

private def symbolicCallWithVariable : StructuralCall :=
  ⟨"Erlang.sample", "identity", [.cons (.atom "head") (.symbol 0)]⟩

private def symbolicCallWithLiteral : StructuralCall :=
  ⟨"Erlang.sample", "identity", [.cons (.atom "head") (.atom "tail")]⟩

private def capturedLocalFunction : Term :=
  .function false "Erlang.sample" "-callback/1-fun-0-" 1 #[.atom "capture"]

private def functionStructuralValuation : Nat → Term
  | 1 => capturedLocalFunction
  | 2 | 3 => .atom "capture"
  | _ => .nil

private def finiteZero (negative : Bool) : Lynx.Term.FiniteFloat :=
  ⟨negative, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

private def partialByte : Term :=
  .bitstring ⟨#[128]⟩ 1 (by decide)

private def fullByte : Term :=
  .bitstring ⟨#[128]⟩ 0 (by decide)

private def symbolicFunctionCall : StructuralCall :=
  ⟨"Erlang.sample", "apply", [.symbol 1]⟩

private def literalFunctionCall : StructuralCall :=
  ⟨"Erlang.sample", "apply",
    [.function false "Erlang.sample" "-callback/1-fun-0-" 1
      (structuralValues [.atom "capture"])]⟩

private def symbolicNestedFunctionCall : StructuralCall :=
  ⟨"Erlang.sample", "apply",
    [.function false "Erlang.sample" "-callback/1-fun-0-" 1
      (structuralValues [.symbol 2])]⟩

private def symbolicTupleCall : StructuralCall :=
  ⟨"Erlang.sample", "identity", [.tuple (structuralValues [.symbol 0, .integer 4])]⟩

private def literalTupleCall : StructuralCall :=
  ⟨"Erlang.sample", "identity", [.tuple (structuralValues [.atom "tail", .integer 4])]⟩

private def repeatedSymbolTupleCall : StructuralCall :=
  ⟨"Erlang.sample", "identity", [.tuple (structuralValues [.symbol 2, .symbol 3])]⟩

private def repeatedLiteralTupleCall : StructuralCall :=
  ⟨"Erlang.sample", "identity",
    [.tuple (structuralValues [.atom "capture", .atom "capture"])]⟩

example : structuralCallMatcher
    (symbolicCallWithVariable.denote sharedStructuralValuation)
    (symbolicCallWithLiteral.denote sharedStructuralValuation) = true := by
  decide

example : symbolicCallWithLiteral.denote sharedStructuralValuation =
    symbolicCallWithVariable.denote sharedStructuralValuation := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher
    (symbolicCallWithVariable.denote sharedStructuralValuation)
    ((⟨"Erlang.other", "identity", [.cons (.atom "head") (.atom "tail")]⟩ : StructuralCall)
      |>.denote sharedStructuralValuation) = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.integer 3, .nil]⟩
    ⟨"Erlang.sample", "identity", [.integer 3, .nil]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.float (finiteZero false)]⟩
    ⟨"Erlang.sample", "identity", [.float (finiteZero false)]⟩ = true := by
  decide

/-- Exact representation matching distinguishes signed zero, even though the
runtime's loose numeric equality treats both encodings as equal. -/
example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.float (finiteZero false)]⟩
    ⟨"Erlang.sample", "identity", [.float (finiteZero true)]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.pid [1, 2]]⟩
    ⟨"Erlang.sample", "identity", [.pid [1, 2]]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.pid [1, 2]]⟩
    ⟨"Erlang.sample", "identity", [.pid [1, 3]]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.reference [4, 5]]⟩
    ⟨"Erlang.sample", "identity", [.reference [4, 5]]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.reference [4, 5]]⟩
    ⟨"Erlang.sample", "identity", [.reference [4, 6]]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [partialByte]⟩
    ⟨"Erlang.sample", "identity", [partialByte]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [partialByte]⟩
    ⟨"Erlang.sample", "identity", [fullByte]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.tuple #[.integer 3, .cons (.atom "x") .nil]]⟩
    ⟨"Erlang.sample", "identity", [.tuple #[.integer 3, .cons (.atom "x") .nil]]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.function false "Erlang.sample" "-callback/1-fun-0-" 1 #[.atom "capture"]]⟩
    ⟨"Erlang.sample", "identity", [.function false "Erlang.sample" "-callback/1-fun-0-" 1 #[.atom "capture"]]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.function false "Erlang.sample" "-callback/1-fun-0-" 1 #[.atom "capture"]]⟩
    ⟨"Erlang.sample", "identity", [.function false "Erlang.sample" "-callback/1-fun-0-" 1 #[.atom "different"]]⟩ = false := by
  decide

example : structuralCallMatcher
    (symbolicFunctionCall.denote functionStructuralValuation)
    (literalFunctionCall.denote functionStructuralValuation) = true := by
  decide

example : literalFunctionCall.denote functionStructuralValuation =
    symbolicFunctionCall.denote functionStructuralValuation := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher (symbolicNestedFunctionCall.denote functionStructuralValuation)
    (literalFunctionCall.denote functionStructuralValuation) = true := by
  decide

example : literalFunctionCall.denote functionStructuralValuation =
    symbolicNestedFunctionCall.denote functionStructuralValuation := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher (symbolicTupleCall.denote sharedStructuralValuation)
    (literalTupleCall.denote sharedStructuralValuation) = true := by
  decide

example : literalTupleCall.denote sharedStructuralValuation =
    symbolicTupleCall.denote sharedStructuralValuation := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher (repeatedSymbolTupleCall.denote functionStructuralValuation)
    (repeatedLiteralTupleCall.denote functionStructuralValuation) = true := by
  decide

example : repeatedLiteralTupleCall.denote functionStructuralValuation =
    repeatedSymbolTupleCall.denote functionStructuralValuation := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher
    (symbolicNestedFunctionCall.denote functionStructuralValuation)
    ((⟨"Erlang.sample", "apply",
      [.function false "Erlang.sample" "-callback/1-fun-0-" 1
        (structuralValues [.atom "different"])]⟩ : StructuralCall)
      |>.denote functionStructuralValuation) = false := by
  decide

example : (⟨"Erlang.sample", "identity", [.nil]⟩ : StructuralCall).denote (fun _ => .nil) =
    (⟨"Erlang.sample", "identity", [.symbol 0]⟩ : StructuralCall).denote (fun _ => .nil) := by
  apply structuralCallMatcher_denote_eq
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.cons (.atom "head") (.atom "tail")]⟩
    ⟨"Erlang.sample", "identity", [.cons (.atom "other") (.atom "tail")]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.map []]⟩
    ⟨"Erlang.sample", "identity", [.map []]⟩ = true := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity", [.map [(.atom "key", .integer 1)]]⟩
    ⟨"Erlang.sample", "identity", [.map [(.atom "key", .integer 2)]]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity",
      [.map [(.atom "key", .integer 1), (.atom "key", .integer 2)]]⟩
    ⟨"Erlang.sample", "identity",
      [.map [(.atom "key", .integer 1), (.atom "key", .integer 2)]]⟩ = true := by
  decide

/-- Raw map matching preserves entry order, even when the map's visible value
would be unchanged. -/
example : structuralCallMatcher
    ⟨"Erlang.sample", "identity",
      [.map [(.atom "a", .integer 1), (.atom "b", .integer 2)]]⟩
    ⟨"Erlang.sample", "identity",
      [.map [(.atom "b", .integer 2), (.atom "a", .integer 1)]]⟩ = false := by
  decide

/-- Shadowed duplicate entries remain part of a raw fact key. -/
example : structuralCallMatcher
    ⟨"Erlang.sample", "identity",
      [.map [(.atom "key", .integer 1), (.atom "key", .integer 2)]]⟩
    ⟨"Erlang.sample", "identity", [.map [(.atom "key", .integer 2)]]⟩ = false := by
  decide

example : structuralCallMatcher
    ⟨"Erlang.sample", "identity",
      [.map [(.map [(.atom "nested-key", .integer 3)],
        .tuple #[.map [(.atom "nested-value", .integer 4)]])]]⟩
    ⟨"Erlang.sample", "identity",
      [.map [(.map [(.atom "nested-key", .integer 3)],
        .tuple #[.map [(.atom "nested-value", .integer 4)]])]]⟩ = true := by
  decide


private def sampleCall : Call :=
  ⟨"Erlang.sample", "identity", [.integer 7]⟩

private def otherCall : Call :=
  ⟨"Erlang.sample", "identity", [.integer 8]⟩

private def sampleClaim : Claim := (sampleCall, .integer 7)

private def wrongModuleCall : Call :=
  ⟨"Erlang.other", "identity", [.integer 7]⟩

private def wrongArgumentsCall : Call :=
  ⟨"Erlang.sample", "identity", [.integer 8]⟩

private def rawMapCall : Call :=
  ⟨"Erlang.sample", "identity",
    [.map [(.atom "a", .integer 1), (.atom "b", .integer 2)]]⟩

private def reorderedRawMapCall : Call :=
  ⟨"Erlang.sample", "identity",
    [.map [(.atom "b", .integer 2), (.atom "a", .integer 1)]]⟩

private def shadowedRawMapCall : Call :=
  ⟨"Erlang.sample", "identity",
    [.map [(.atom "key", .integer 1), (.atom "key", .integer 2)]]⟩

private def visibleMapCall : Call :=
  ⟨"Erlang.sample", "identity", [.map [(.atom "key", .integer 2)]]⟩

example : sourceReturnFact sampleCall
    [.otherTag, .malformedReturns, .returns wrongArgumentsCall (.integer 0),
      .returns sampleCall (.integer 7), .returns sampleCall (.integer 8)] =
    some (.integer 7) := by
  rfl

/-- Raw map-list order is part of `sr.return-fact`'s host-language key match;
the first entry that only compares equal under visible map equality is skipped. -/
example : sourceReturnFact rawMapCall
    [.returns reorderedRawMapCall (.integer 0),
      .returns rawMapCall (.integer 7)] = some (.integer 7) := by
  rfl

/-- Shadowed entries cannot collide with a visible-map-only key. -/
example : sourceReturnFact visibleMapCall
    [.returns shadowedRawMapCall (.integer 0),
      .returns visibleMapCall (.integer 9)] = some (.integer 9) := by
  rfl

example : sourceScopedFact sampleCall
    [.otherContextNode, .malformedScopedReturnFacts,
      .scopedReturnFacts [.returns sampleCall (.integer 7)],
      .scopedReturnFacts [.returns sampleCall (.integer 8)]] =
    .answer (some (.integer 7)) := by
  rfl

/-- The runtime returns immediately from the first structurally valid scope,
even if that scope has no matching fact. A lower matching scope is not read. -/
example : sourceScopedFact sampleCall
    [.otherContextNode, .scopedReturnFacts [.malformedReturns],
      .scopedReturnFacts [.returns sampleCall (.integer 7)]] = .answer none := by
  rfl

/-- A singleton scoped tag with a non-list payload is outside the restricted
interpreter and is marked unsupported instead of being treated as a miss. -/
example : sourceScopedFact sampleCall [.unsupportedScopedPayload] =
    .unsupportedPayload := by
  rfl

private def sampleMatcher : CallMatcher
  | ⟨"Erlang.sample", "identity", [.integer 7]⟩,
    ⟨"Erlang.sample", "identity", [.integer 7]⟩ => true
  | _, _ => false

private theorem sampleMatcher_sound (query candidate : Call)
    (matchResult : sampleMatcher query candidate = true) : candidate = query := by
  unfold sampleMatcher at matchResult
  split at matchResult <;> simp_all

private def sampleEvaluator : Call → Evaluation Term
  | ⟨"Erlang.sample", "identity", [.integer 7]⟩ => .returned (.integer 7)
  | ⟨"Erlang.sample", "valid", [_]⟩ => .returned (.atom "true")
  | ⟨"Erlang.sample", "fixed", []⟩ => .returned (.atom "true")
  | _ => .blocked "unknown call"

private theorem sampleEvaluation : Evaluates sampleEvaluator sampleClaim := by
  simp [Evaluates, sampleEvaluator, sampleClaim, sampleCall]

private def sampleModel (call : Call) (value : Term) : Prop :=
  sampleEvaluator call = .returned value

private def sampleClaimModel (claim : Claim) : Prop := sampleModel claim.1 claim.2

private theorem sampleEvaluatorSound (claim : Claim)
    (evaluated : Evaluates sampleEvaluator claim) : sampleModel claim.1 claim.2 :=
  evaluated

private def fixedClaim : Claim :=
  (⟨"Erlang.sample", "fixed", []⟩, .atom "true")

private def witnessBody (value : Term) : ReturnGoal Claim :=
  .both (.returns (⟨"Erlang.sample", "valid", [value]⟩, .atom "true"))
    (.returns fixedClaim)

private theorem validEvaluation (value : Term) :
    Evaluates sampleEvaluator (⟨"Erlang.sample", "valid", [value]⟩, .atom "true") := rfl

private theorem fixedEvaluation : Evaluates sampleEvaluator fixedClaim := rfl

example : ReturnJudgment (Evaluates sampleEvaluator) (factsContext [sampleClaim])
    (.returns sampleClaim) := by
  exact fact_hypothesis (List.mem_cons_self ..)

example : sampleClaim ≠ (otherCall, .integer 7) := by
  intro equal
  injection equal with calls
  cases calls

example : lookupCallFact sampleMatcher sampleCall [sampleClaim] = some (.integer 7) := by
  simp [lookupCallFact, sampleMatcher, sampleClaim, sampleCall]

example : lookupCallFact sampleMatcher wrongModuleCall [sampleClaim] = none := by
  simp [lookupCallFact, sampleMatcher, sampleClaim, sampleCall,
    wrongModuleCall]

example : lookupCallFact sampleMatcher wrongArgumentsCall [sampleClaim] = none := by
  simp [lookupCallFact, sampleMatcher, sampleClaim, sampleCall,
    wrongArgumentsCall]

example : lookupCallFact sampleMatcher sampleCall
    [(sampleCall, .integer 7), (sampleCall, .integer 8)] = some (.integer 7) := by
  simp [lookupCallFact, sampleMatcher, sampleCall]

example : ∃ before after candidate,
    [(sampleCall, Term.integer 7), (sampleCall, Term.integer 8)] =
      before ++ (candidate, Term.integer 7) :: after ∧
    sampleMatcher sampleCall candidate = true ∧
    ∀ earlier ∈ before, sampleMatcher sampleCall earlier.1 = false := by
  have found : lookupCallFact sampleMatcher sampleCall
      [(sampleCall, Term.integer 7), (sampleCall, Term.integer 8)] = some (Term.integer 7) := by
    simp [lookupCallFact, sampleMatcher, sampleCall]
  exact lookupCallFact_first found

example : lookupScopedCallFact sampleMatcher sampleCall
    [[(wrongModuleCall, .integer 0)], [(sampleCall, .integer 7)],
      [(sampleCall, .integer 8)]] = some (.integer 7) := by
  simp [lookupScopedCallFact, lookupCallFact, sampleMatcher,
    sampleCall, wrongModuleCall]

example : ∃ before facts after,
    [[(wrongModuleCall, .integer 0)], [(sampleCall, .integer 7)],
      [(sampleCall, .integer 8)]] = before ++ facts :: after ∧
    lookupCallFact sampleMatcher sampleCall facts = some (.integer 7) ∧
    ∀ earlier ∈ before, lookupCallFact sampleMatcher sampleCall earlier = none := by
  exact lookupScopedCallFact_first (matchResult := sampleMatcher) (key := sampleCall) (by
    simp [lookupScopedCallFact, lookupCallFact, sampleMatcher, sampleCall, wrongModuleCall])

example : factOverrideAllowed sampleCall true = true := by decide

example : factOverrideAllowed sampleCall false = false := by
  decide

example : factOverrideAllowed
    ⟨"Erlang.erlang", "++", [.nil, .nil]⟩ false = true := by
  decide

/-- Source facts are accepted only for a non-builtin call with a real source
definition, except for the exact two-argument Erlang `++` special case. -/
example : sourceFactOverrideAllowed sampleCall false true = true := by
  decide

example : sourceFactOverrideAllowed sampleCall true true = false := by
  decide

example : sourceFactOverrideAllowed
    ⟨"Erlang.erlang", "++", [.nil, .nil]⟩ true false = true := by
  decide

example : sourceFactOverrideAllowed
    ⟨"Erlang.erlang", "++", [.nil]⟩ true true = false := by
  decide

private def sampleSourceDefinition : SourceDefinition :=
  ⟨"Erlang.sample", "identity", 1⟩

example : sourceHasDefinition sampleCall [sampleSourceDefinition] = true := by
  decide

/-- Source definition lookup keys use module/name/arity, not argument values. -/
example : sourceHasDefinition otherCall [sampleSourceDefinition] = true := by
  decide

example : sourceHasDefinition wrongModuleCall [sampleSourceDefinition] = false := by
  decide

example : sourceHasDefinition
    ⟨"Erlang.sample", "identity", [.integer 1, .integer 2]⟩
    [sampleSourceDefinition] = false := by
  decide

example : sourceEvalCallFact (fun _ => .returned (.integer 0)) sampleCall
    (some (.integer 7)) true true = .returned (.integer 0) := by
  rfl

example : sourceEvalCallFact (fun _ => .returned (.integer 0)) sampleCall
    (some (.integer 7)) false true = .returned (.integer 7) := by
  rfl

example : sourceEvalCallFact (fun _ => .returned (.integer 0))
    ⟨"Erlang.erlang", "++", [.nil, .nil]⟩ (some (.integer 7)) true false =
      .returned (.integer 7) := by
  rfl

example : sourceEvalCallFactFromDefinitions
    (fun _ => .returned (.integer 0)) sampleCall (some (.integer 7)) false
    [sampleSourceDefinition] = .returned (.integer 7) := by
  rfl

example : sourceEvalCallFactFromDefinitions
    (fun _ => .returned (.integer 0)) sampleCall (some (.integer 7)) true
    [sampleSourceDefinition] = .returned (.integer 0) := by
  rfl

/-- The outer `sr.eval-call` fuel guard happens before fact lookup or
`sr.eval-call-fact`; a valid fact cannot bypass exhausted fuel. -/
example : sourceEvalCall (fun _ _ _ => .evaluated (.returned (.integer 0))) sampleCall false
    [sampleSourceDefinition]
    [.scopedReturnFacts [.returns sampleCall (.integer 7)]] 0 =
      .evaluated (.blocked "fuel-exhausted") := by
  rfl

example : sourceEvalCall (fun _ _ _ => .evaluated (.returned (.integer 0))) sampleCall false
    [sampleSourceDefinition]
    [.scopedReturnFacts [.returns sampleCall (.integer 7)]] 1 =
      .evaluated (.returned (.integer 7)) := by
  rfl

private def nestedOriginalEvaluator : SourceOriginalEvaluator :=
  fun call context fuel =>
    if structuralCallMatcher call otherCall then
      sourceEvalCall (fun _ _ _ => .evaluated (.returned (.integer 0)))
        sampleCall false [sampleSourceDefinition] context fuel
    else .evaluated (.returned (.integer 0))

/-- `sr.eval-call-with-facts` evaluates the outer source body without applying
the injected outer fact. The inner call sees both facts and selects its own. -/
example : sourceEvalCallWithFacts nestedOriginalEvaluator otherCall [] 1
    [.returns otherCall (.integer 99), .returns sampleCall (.integer 7)] =
      .evaluated (.returned (.integer 7)) := by
  rfl

example : sampleModel sampleCall (.integer 7) := by
  exact sampleEvaluatorSound sampleClaim sampleEvaluation

example : evalCallFact sampleMatcher sampleEvaluator sampleCall true [[sampleClaim]] =
    .returned (.integer 7) := by
  simp [evalCallFact, applicableScopedFact, factOverrideAllowed,
    lookupScopedCallFact, lookupCallFact, sampleMatcher,
    sampleCall, sampleClaim]

example : sampleModel sampleCall (.integer 7) := by
  apply evalCallFact_sound (matchResult := sampleMatcher) (evaluate := sampleEvaluator) (key := sampleCall)
    (isSourceDefinition := true) (scopes := [[sampleClaim]])
  · exact sampleMatcher_sound
  · intro facts scopeMember claim claimMember
    simp only [List.mem_singleton] at scopeMember
    subst facts
    simp only [List.mem_singleton] at claimMember
    subst claim
    exact sampleEvaluation
  · intro call result evaluated
    exact sampleEvaluatorSound (call, result) evaluated
  · simp [evalCallFact, applicableScopedFact, factOverrideAllowed,
      lookupScopedCallFact, lookupCallFact, sampleMatcher, sampleCall, sampleClaim]

/-- Substitution is not safe without authentication: a forged first fact
shadows a later fact and changes the returned value. -/
example : evalCallFact sampleMatcher sampleEvaluator sampleCall true
    [[(sampleCall, .integer 8), sampleClaim]] = .returned (.integer 8) := by
  simp [evalCallFact, applicableScopedFact, factOverrideAllowed,
    lookupScopedCallFact, lookupCallFact, sampleMatcher,
    sampleCall]

example : ¬ sampleModel sampleCall (.integer 8) := by
  simp [sampleModel, sampleEvaluator, sampleCall]

example : ∀ premise ∈ factsContext [sampleClaim], premise.Holds sampleClaimModel := by
  apply facts_context_sound
  intro claim member
  simp only [List.mem_singleton] at member
  subst claim
  exact sampleEvaluation

/-- A call-valued evaluator fact can be applied through an implication in one
unchanged context; the semantic conclusion follows from the explicit evaluator
soundness premise. -/
example : sampleModel sampleCall (.integer 7) := by
  let fact : ReturnJudgment (Evaluates sampleEvaluator) [] (.returns sampleClaim) :=
    .evaluate sampleEvaluation
  let identity : ReturnJudgment (Evaluates sampleEvaluator) []
      (.implies (.returns sampleClaim) (.returns sampleClaim)) :=
    .intro (.hypothesis (List.mem_cons_self ..))
  exact (apply_exact_call identity fact).sound sampleEvaluatorSound (by
    intro premise member
    simp at member)

/-- The existential witness occurs in the exact call key inside the branch.
The branch projects a witness independent claim, and that claim is proved in
the unchanged outer context. -/
example : ReturnJudgment (Evaluates sampleEvaluator) [] (.returns fixedClaim) := by
  let existsClaim : ReturnJudgment (Evaluates sampleEvaluator) []
      (.someTerm witnessBody) :=
    .someTermIntro (value := .nil)
      (.bothIntro (.evaluate (validEvaluation .nil)) (.evaluate fixedEvaluation))
  exact eliminate_scoped_witness existsClaim (fun _ =>
    .bothRight (.hypothesis (List.mem_cons_self ..)))

example : sampleModel fixedClaim.1 fixedClaim.2 := by
  let existsClaim : ReturnJudgment (Evaluates sampleEvaluator) []
      (.someTerm witnessBody) :=
    .someTermIntro (value := .nil)
      (.bothIntro (.evaluate (validEvaluation .nil)) (.evaluate fixedEvaluation))
  exact eliminate_scoped_witness_sound existsClaim (fun _ =>
    .bothRight (.hypothesis (List.mem_cons_self ..))) sampleEvaluatorSound (by
      intro premise member
      simp at member)

end LynxTest.ShenScopedReturnFacts

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ScopedReturnFacts #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkModule `LynxTest.ShenScopedReturnFacts #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.fact_hypothesis
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.facts_context_sound
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.lookupCallFact_origin
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.lookupCallFact_first
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.lookupScopedCallFact_origin
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.lookupScopedCallFact_first
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.evalCallFact_sound
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.evalCallFact
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.apply_exact_call
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.ReturnValue.normalize_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.evaluates_bounded_integer
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.normalize_return_claim
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.eliminate_scoped_witness_sound
    #[``propext, ``Quot.sound]
