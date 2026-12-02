module

public import Lynx.Shen.Reference

/-! A reusable semantic interface for the scoped, call-valued fragment of the
Shen return judgment. Atomic claims name a resolved call and its exact returned
term. `Call` records the actual key passed to fact lookup; after a
`normalize-return` rule, that is the normalized key. Runtime lookup itself does
not normalize either the query or stored facts. Evaluator and matcher
correspondence remain explicit assumptions. -/

namespace Lynx.Shen.ScopedReturnFacts

open Lynx

/-- A resolved call identity includes every argument, so facts for different
calls cannot be confused by name or arity alone. -/
public structure Call where
  moduleName : String
  functionName : String
  arguments : List Term

public abbrev Claim := Call × Term

public abbrev ReturnJudgment (evaluates : Claim → Prop) :=
  ReturnProof evaluates

/-- Turn a list of exact call results into the corresponding logical context. -/
@[expose] public def factsContext (facts : List Claim) : List (ReturnGoal Claim) :=
  facts.map ReturnGoal.returns

/-- The executable evaluator established an exact successful return. -/
@[expose] public def Evaluates (evaluate : Call → Evaluation Term) : Claim → Prop :=
  fun claim => evaluate claim.1 = .returned claim.2

/-- The runtime supplies an exact equality test over resolved calls. Its
soundness is a separate premise because `Term` intentionally has no generic
`DecidableEq` instance. -/
public abbrev CallMatcher := Call → Call → Bool

/-- The return evaluator's primitive resolved-value fragment. The constructor
set is intentionally limited to integers, atoms, nil, and conses. -/
public inductive StructuralValue where
  | symbol : Nat → StructuralValue
  | integer : Int → StructuralValue
  | atom : String → StructuralValue
  | nil : StructuralValue
  | cons : StructuralValue → StructuralValue → StructuralValue

/-- A call before its symbolic values have been resolved. -/
public structure StructuralCall where
  moduleName : String
  functionName : String
  arguments : List StructuralValue

/-- A deterministic shared valuation resolves each symbol to one runtime term. -/
@[expose] public def StructuralValue.denote (valuation : Nat → Term) : StructuralValue → Term
  | .symbol id => valuation id
  | .integer value => .integer value
  | .atom name => .atom name
  | .nil => .nil
  | .cons head tail => .cons (head.denote valuation) (tail.denote valuation)

@[expose] public def StructuralCall.denote (valuation : Nat → Term)
    (call : StructuralCall) : Call :=
  ⟨call.moduleName, call.functionName, call.arguments.map (StructuralValue.denote valuation)⟩

/-- Structural equality for the primitive runtime terms used in a fact key.
Unsupported term constructors never match. -/
@[expose] public def structuralTermMatches : Term → Term → Bool
  | .integer left, .integer right => decide (left = right)
  | .atom left, .atom right => decide (left = right)
  | .nil, .nil => true
  | .cons leftHead leftTail, .cons rightHead rightTail =>
      structuralTermMatches leftHead rightHead && structuralTermMatches leftTail rightTail
  | _, _ => false

@[expose] public def structuralArgumentsMatch : List Term → List Term → Bool
  | [], [] => true
  | left :: lefts, right :: rights =>
      structuralTermMatches left right && structuralArgumentsMatch lefts rights
  | _, _ => false

/-- A concrete `CallMatcher` that implements structural equality on the
resolved primitive fragment used above. -/
@[expose] public def structuralCallMatcher : CallMatcher := fun query candidate =>
  decide (query.moduleName = candidate.moduleName) &&
    decide (query.functionName = candidate.functionName) &&
    structuralArgumentsMatch query.arguments candidate.arguments

public theorem structuralTermMatches_sound (left right : Term)
    (matched : structuralTermMatches left right = true) : left = right := by
  have all : ∀ term, ∀ other, structuralTermMatches term other = true → term = other := by
    intro term
    induction term using Term.induct with
    | integer value => intro other h; cases other <;> simp_all [structuralTermMatches]
    | float value => intro other h; cases other <;> simp_all [structuralTermMatches]
    | atom name => intro other h; cases other <;> simp_all [structuralTermMatches]
    | reference id => intro other h; cases other <;> simp_all [structuralTermMatches]
    | function external module name arity captures _ =>
        intro other h; cases other <;> simp_all [structuralTermMatches]
    | pid id => intro other h; cases other <;> simp_all [structuralTermMatches]
    | tuple values _ => intro other h; cases other <;> simp_all [structuralTermMatches]
    | map entries _ => intro other h; cases other <;> simp_all [structuralTermMatches]
    | nil => intro other h; cases other <;> simp_all [structuralTermMatches]
    | cons head tail headIH tailIH =>
        intro other h
        cases other <;> simp_all [structuralTermMatches]
        case cons otherHead otherTail =>
            rcases h with ⟨headMatch, tailMatch⟩
            have headEq := headIH otherHead headMatch
            have tailEq := tailIH otherTail tailMatch
            cases headEq
            cases tailEq
            simp
    | bitstring bytes bits valid => intro other h; cases other <;> simp_all [structuralTermMatches]
  exact all left right matched

public theorem structuralArgumentsMatch_sound (left right : List Term)
    (matched : structuralArgumentsMatch left right = true) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [structuralArgumentsMatch] at matched ⊢
  | cons head tail ih =>
      cases right with
      | nil => simp [structuralArgumentsMatch] at matched
      | cons rightHead rightTail =>
          simp only [structuralArgumentsMatch, Bool.and_eq_true] at matched
          rcases matched with ⟨headMatch, tailMatch⟩
          have headEq := structuralTermMatches_sound head rightHead headMatch
          have tailEq := ih rightTail tailMatch
          cases headEq
          cases tailEq
          rfl

/-- Every successful structural matcher result identifies the full resolved
call key. -/
public theorem structuralCallMatcher_sound (query candidate : Call)
    (matched : structuralCallMatcher query candidate = true) : candidate = query := by
  simp only [structuralCallMatcher, Bool.and_eq_true] at matched
  rcases matched with ⟨⟨moduleEq, nameEq⟩, argsEq⟩
  have argumentsEq := structuralArgumentsMatch_sound query.arguments candidate.arguments argsEq
  cases query
  cases candidate
  simp_all

/-- Successful matching of two symbolic keys implies equality after both are
resolved with the same deterministic valuation. -/
public theorem structuralCallMatcher_denote_eq (valuation : Nat → Term)
    (query candidate : StructuralCall)
    (matched : structuralCallMatcher (query.denote valuation) (candidate.denote valuation) = true) :
    candidate.denote valuation = query.denote valuation :=
  structuralCallMatcher_sound _ _ matched

/-- Runtime fact lookup uses the resolved module, function, and complete
argument list through `CallMatcher`; it returns the first matching result. The
list order is semantically significant. -/
@[expose] public def lookupCallFact (matchResult : CallMatcher) (key : Call) :
    List Claim → Option Term
  | [] => none
  | (candidate, value) :: rest =>
      if matchResult key candidate then some value else lookupCallFact matchResult key rest

/-- Context entries are searched from the innermost scope outward. Non-fact
context entries are omitted because they do not affect `sr.scoped-fact`. -/
@[expose] public def lookupScopedCallFact (matchResult : CallMatcher) (key : Call) :
    List (List Claim) → Option Term
  | [] => none
  | facts :: rest =>
      match lookupCallFact matchResult key facts with
      | some value => some value
      | none => lookupScopedCallFact matchResult key rest

/-- `eval-call-fact` may replace a source-defined call with its authenticated
fact. The Boolean says that runtime classification has already established a
non-builtin source definition. Erlang's binary append is the one builtin
special case in the runtime. -/
@[expose] public def factOverrideAllowed (key : Call) (isSourceDefinition : Bool) : Bool :=
  if isSourceDefinition then true else
    match key.moduleName, key.functionName, key.arguments with
    | "Erlang.erlang", "++", [_, _] => true
    | _, _, _ => false

@[expose] public def applicableScopedFact (matchResult : CallMatcher) (key : Call)
    (isSourceDefinition : Bool)
    (scopes : List (List Claim)) : Option Term :=
  if factOverrideAllowed key isSourceDefinition then lookupScopedCallFact matchResult key scopes else none

/-- The fact-aware evaluator either uses the first applicable exact fact or
falls back to ordinary evaluation of that same resolved call. -/
@[expose] public def evalCallFact (matchResult : CallMatcher) (evaluate : Call → Evaluation Term)
    (key : Call) (isSourceDefinition : Bool) (scopes : List (List Claim)) : Evaluation Term :=
  match applicableScopedFact matchResult key isSourceDefinition scopes with
  | some value => .returned value
  | none => evaluate key

/-- Any fact returned by list lookup originated in that list at the exact
resolved call key. -/
public theorem lookupCallFact_origin {matchResult : CallMatcher} {key : Call}
    {facts : List Claim} {value : Term}
    (found : lookupCallFact matchResult key facts = some value) :
    ∃ candidate, (candidate, value) ∈ facts ∧ matchResult key candidate = true := by
  induction facts with
  | nil => simp [lookupCallFact] at found
  | cons fact rest ih =>
      rcases fact with ⟨candidate, result⟩
      by_cases same : matchResult key candidate = true
      · simp [lookupCallFact, same] at found
        cases found
        exact ⟨candidate, List.mem_cons_self, same⟩
      · simp [lookupCallFact, same] at found
        obtain ⟨source, member, matched⟩ := ih found
        exact ⟨source, List.mem_cons_of_mem _ member, matched⟩

/-- Lookup returns the first matching fact in list order. Every preceding fact
has a different call identity according to the supplied exact matcher. -/
public theorem lookupCallFact_first {matchResult : CallMatcher} {key : Call}
    {facts : List Claim} {value : Term}
    (found : lookupCallFact matchResult key facts = some value) :
    ∃ before after candidate,
      facts = before ++ (candidate, value) :: after ∧
      matchResult key candidate = true ∧
      ∀ earlier ∈ before, matchResult key earlier.1 = false := by
  induction facts with
  | nil => simp [lookupCallFact] at found
  | cons fact rest ih =>
      rcases fact with ⟨candidate, result⟩
      by_cases same : matchResult key candidate = true
      · simp [lookupCallFact, same] at found
        cases found
        refine ⟨[], rest, candidate, ?_, same, ?_⟩
        · simp
        · intro earlier member
          simp at member
      · simp [lookupCallFact, same] at found
        obtain ⟨before, after, selected, listEq, selectedMatches, previousDiffer⟩ := ih found
        refine ⟨(candidate, result) :: before, after, selected, ?_, selectedMatches, ?_⟩
        · simp [listEq]
        · intro earlier member
          simp only [List.mem_cons] at member
          rcases member with sameHead | inBefore
          · cases sameHead
            cases matcherResult : matchResult key candidate with
            | false => rfl
            | true => exact False.elim (same matcherResult)
          · exact previousDiffer earlier inBefore

/-- A scoped lookup's result comes from an exact matching fact in one of the
searched scopes. Earlier matching facts shadow later ones. -/
public theorem lookupScopedCallFact_origin {matchResult : CallMatcher} {key : Call}
    {scopes : List (List Claim)} {value : Term}
    (found : lookupScopedCallFact matchResult key scopes = some value) :
    ∃ facts candidate, facts ∈ scopes ∧ (candidate, value) ∈ facts ∧
      matchResult key candidate = true := by
  induction scopes with
  | nil => simp [lookupScopedCallFact] at found
  | cons facts rest ih =>
      simp only [lookupScopedCallFact] at found
      cases localFact : lookupCallFact matchResult key facts with
      | none =>
          simp [localFact] at found
          obtain ⟨source, candidate, inRest, member, matched⟩ := ih found
          exact ⟨source, candidate, List.mem_cons_of_mem _ inRest, member, matched⟩
      | some localValue =>
          simp [localFact] at found
          cases found
          obtain ⟨candidate, member, matched⟩ := lookupCallFact_origin localFact
          exact ⟨facts, candidate, List.mem_cons_self, member, matched⟩

/-- Scoped lookup selects the first scope that contains a matching fact; all
earlier fact scopes miss the call. -/
public theorem lookupScopedCallFact_first {matchResult : CallMatcher} {key : Call}
    {scopes : List (List Claim)} {value : Term}
    (found : lookupScopedCallFact matchResult key scopes = some value) :
    ∃ before facts after,
      scopes = before ++ facts :: after ∧
      lookupCallFact matchResult key facts = some value ∧
      ∀ earlier ∈ before, lookupCallFact matchResult key earlier = none := by
  induction scopes with
  | nil => simp [lookupScopedCallFact] at found
  | cons facts rest ih =>
      cases localFact : lookupCallFact matchResult key facts with
      | none =>
          simp [lookupScopedCallFact, localFact] at found
          obtain ⟨before, selectedFacts, after, listEq, selected, previousMisses⟩ := ih found
          refine ⟨facts :: before, selectedFacts, after, ?_, selected,
            ?_⟩
          · simp [listEq]
          · intro earlier member
            simp only [List.mem_cons] at member
            rcases member with sameHead | inBefore
            · cases sameHead
              exact localFact
            · exact previousMisses earlier inBefore
      | some localValue =>
          simp [lookupScopedCallFact, localFact] at found
          cases found
          exact ⟨[], facts, rest, by simp, localFact, by
            intro earlier member
            simp at member⟩

/-- If every stored fact is an authenticated successful evaluation and ordinary
evaluation is sound for the application semantics, fact substitution preserves
that same semantics. -/
public theorem evalCallFact_sound {evaluate : Call → Evaluation Term}
    {interprets : Call → Term → Prop} {key : Call} {isSourceDefinition : Bool}
    {scopes : List (List Claim)} {value : Term} {matchResult : CallMatcher}
    (matchesSound : ∀ query candidate, matchResult query candidate = true → candidate = query)
    (factsAuthenticated : ∀ facts ∈ scopes, ∀ claim ∈ facts,
      evaluate claim.1 = .returned claim.2)
    (evaluationSound : ∀ call result, evaluate call = .returned result → interprets call result)
    (returned : evalCallFact matchResult evaluate key isSourceDefinition scopes = .returned value) :
    interprets key value := by
  cases factResult : applicableScopedFact matchResult key isSourceDefinition scopes with
  | none =>
      simp [evalCallFact, factResult] at returned
      exact evaluationSound key value returned
  | some factValue =>
      have valueEq : factValue = value := by
        simpa [evalCallFact, factResult] using returned
      subst value
      have scopedResult : lookupScopedCallFact matchResult key scopes = some factValue := by
        unfold applicableScopedFact at factResult
        by_cases allowed : factOverrideAllowed key isSourceDefinition = true
        · simp [allowed] at factResult
          exact factResult
        · simp [allowed] at factResult
      obtain ⟨facts, candidate, factsIn, claimIn, matched⟩ :=
        lookupScopedCallFact_origin scopedResult
      have exactCall := matchesSound key candidate matched
      subst candidate
      exact evaluationSound key factValue
        (factsAuthenticated facts factsIn (key, factValue) claimIn)

/-- A fact becomes a hypothesis only when its complete call identity and
returned term occur in the current lexical fact list. -/
public theorem fact_hypothesis {evaluate : Call → Evaluation Term}
    {facts : List Claim} {claim : Claim} (member : claim ∈ facts) :
    ReturnJudgment (Evaluates evaluate) (factsContext facts) (.returns claim) := by
  apply ReturnProof.hypothesis
  exact List.mem_map.mpr ⟨claim, member, rfl⟩

/-- The validity of each listed exact call result supplies the semantic
assumptions for exactly the generated fact context. -/
public theorem facts_context_sound {returns : Claim → Prop}
    {facts : List Claim}
    (valid : ∀ claim ∈ facts, returns claim) :
    ∀ premise ∈ factsContext facts, premise.Holds returns := by
  intro premise member
  rcases List.mem_map.mp member with ⟨claim, claimIn, rfl⟩
  exact valid claim claimIn

/-- Implication application combines proofs only when both judgments share the
same lexical context. -/
public theorem apply_exact_call {evaluate : Claim → Prop}
    {context : List (ReturnGoal Claim)} {premise conclusion : Claim}
    (function : ReturnJudgment evaluate context
      (.implies (.returns premise) (.returns conclusion)))
    (argument : ReturnJudgment evaluate context (.returns premise)) :
    ReturnJudgment evaluate context (.returns conclusion) :=
  .apply function argument

/-- Existential elimination keeps the witness fact inside the branch context.
The conclusion is checked in the unchanged outer context, so the branch witness
cannot escape. -/
public theorem eliminate_scoped_witness {evaluate : Claim → Prop}
    {context : List (ReturnGoal Claim)} {witnessBody : Term → ReturnGoal Claim}
    {goal : ReturnGoal Claim}
    (witness : ReturnJudgment evaluate context (.someTerm witnessBody))
    (branch : ∀ value, ReturnJudgment evaluate
      (witnessBody value :: context) goal) :
    ReturnJudgment evaluate context goal :=
  .someTermElim witness branch

/-- Soundness of this call-valued proof fragment under an explicit evaluator
soundness assumption and assumptions for the current lexical context. -/
public theorem ReturnJudgment.sound {evaluate : Claim → Prop}
    {returns : Claim → Prop} {context : List (ReturnGoal Claim)}
    {goal : ReturnGoal Claim}
    (proof : ReturnJudgment evaluate context goal)
    (evaluationSound : ∀ claim, evaluate claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    goal.Holds returns :=
  ReturnProof.sound proof evaluationSound assumptions

/-- The scoped existential rule is semantically valid: the witness is used to
prove the body locally, while no witness assumption is available to `goal`. -/
public theorem eliminate_scoped_witness_sound {evaluate : Claim → Prop}
    {returns : Claim → Prop} {context : List (ReturnGoal Claim)}
    {witnessBody : Term → ReturnGoal Claim} {goal : ReturnGoal Claim}
    (witness : ReturnJudgment evaluate context (.someTerm witnessBody))
    (branch : ∀ value, ReturnJudgment evaluate
      (witnessBody value :: context) goal)
    (evaluationSound : ∀ claim, evaluate claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    goal.Holds returns := by
  exact (eliminate_scoped_witness witness branch).sound evaluationSound assumptions

end Lynx.Shen.ScopedReturnFacts
