module

public import Lynx.Term

/-! Small kernel-checked facts intended for the pure Shen certificate checker.

These are kept under `Lynx.Shen` until the executable certificate judgments
have a settled Lean representation. -/

namespace Lynx.Shen

/-- A structural list case split over an arbitrary Erlang term. The cons case
gets an induction hypothesis for its tail, while every non-list constructor is
handled by the complement case. -/
@[elab_as_elim] public theorem termListInduct {motive : Term → Prop} (term : Term)
    (nil : motive .nil)
    (cons : ∀ head tail, motive tail → motive (.cons head tail))
    (other : ∀ value, (value ≠ .nil) → (∀ head tail, value ≠ .cons head tail) → motive value) :
    motive term := by
  induction term using Term.induct with
  | nil => exact nil
  | cons head tail _ ihTail => exact cons head tail ihTail
  | integer value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | float value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | atom value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | reference value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | function external module name arity captures ih =>
      exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | pid value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | tuple values ih => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | map entries ih => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | bitstring bytes lastBits valid => exact other _ (by intro h; cases h) (by intros; intro h; cases h)

/-- Outcomes of symbolic evaluation keep successful returns distinct from
blocked evaluation. A blocked result records lack of a decision, not an Erlang
exception and not a successful return. -/
public inductive Evaluation (α : Type) where
  | returned (value : α)
  | blocked (reason : String)
  deriving Repr, DecidableEq

/-- Whether symbolic evaluation returned a value. -/
@[expose] public def Evaluation.didReturn : Evaluation α → Bool
  | .returned _ => true
  | .blocked _ => false

@[simp] public theorem Evaluation.didReturn_returned (value : α) :
    (Evaluation.returned value).didReturn = true := rfl

@[simp] public theorem Evaluation.didReturn_blocked {α : Type} (reason : String) :
    (Evaluation.blocked reason : Evaluation α).didReturn = false := rfl

/-- A positive return test exposes the returned value. -/
public theorem Evaluation.returned_of_didReturn {result : Evaluation α}
    (returned : result.didReturn = true) : ∃ value, result = .returned value := by
  cases result with
  | returned value => exact ⟨value, rfl⟩
  | blocked reason => simp [Evaluation.didReturn] at returned

/-- A blocked evaluation cannot be mistaken for a returned value. -/
public theorem Evaluation.blocked_didReturn_false {α : Type} (reason : String) :
    (Evaluation.blocked reason : Evaluation α).didReturn ≠ true := by
  simp [Evaluation.didReturn]

/-- An atom represents a claim that a specific call successfully returns a
specific value. The interpretation supplies the call semantics. -/
public inductive ReturnGoal (Atom : Type) where
  | returns (claim : Atom)
  | implies (premise conclusion : ReturnGoal Atom)

@[expose] public def ReturnGoal.Holds (returns : Atom → Prop) : ReturnGoal Atom → Prop
  | .returns claim => returns claim
  | .implies premise conclusion => premise.Holds returns → conclusion.Holds returns

/-- Derivation rules for the scoped return judgment. The evaluator may
establish only an approved atomic return claim. -/
public inductive ReturnProof {Atom : Type} (evaluates : Atom → Prop) :
    List (ReturnGoal Atom) → ReturnGoal Atom → Prop where
  | hypothesis : goal ∈ context → ReturnProof evaluates context goal
  | intro : ReturnProof evaluates (premise :: context) conclusion →
      ReturnProof evaluates context (.implies premise conclusion)
  | apply : ReturnProof evaluates context (.implies premise conclusion) →
      ReturnProof evaluates context premise → ReturnProof evaluates context conclusion
  | evaluate : evaluates claim → ReturnProof evaluates context (.returns claim)

/-- Every checked derivation preserves truth under sound atomic evaluation
and the assumptions in its own context. -/
public theorem ReturnProof.sound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : ReturnGoal Atom}
    (proof : ReturnProof evaluates context goal)
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) : goal.Holds returns := by
  induction proof with
  | hypothesis member => exact assumptions _ member
  | intro _ ih =>
      intro premise
      apply ih
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact premise
      · exact assumptions _ member
  | apply _ _ ihFunction ihArgument => exact ihFunction assumptions (ihArgument assumptions)
  | evaluate evaluated => exact evaluationSound _ evaluated

/-- A certificate may assume the tail goal in the cons branch. All other
branches are proved in the original context. -/
public theorem ReturnProof.listInductionSound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : Term → ReturnGoal Atom}
    (term : Term)
    (nil : ReturnProof evaluates context (goal .nil))
    (cons : ∀ head tail, ReturnProof evaluates (goal tail :: context) (goal (.cons head tail)))
    (other : ∀ value, value ≠ .nil → (∀ head tail, value ≠ .cons head tail) →
      ReturnProof evaluates context (goal value))
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    (goal term).Holds returns :=
  termListInduct term
    (nil.sound evaluationSound assumptions)
    (fun head tail ih =>
      (cons head tail).sound evaluationSound (by
        intro premise member
        rcases List.mem_cons.mp member with rfl | member
        · exact ih
        · exact assumptions premise member))
    (fun value notNil notCons => (other value notNil notCons).sound evaluationSound assumptions)

end Lynx.Shen
