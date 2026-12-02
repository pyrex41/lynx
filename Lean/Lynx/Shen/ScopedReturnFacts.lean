module

public import Lynx.Shen.Reference

/-! A reusable semantic interface for the scoped, call-valued fragment of the
Shen return judgment. Atomic claims name a resolved call and its exact returned
term. Soundness of the executable evaluator is an explicit parameter; this
module does not establish that the production Shen evaluator implements it. -/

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
