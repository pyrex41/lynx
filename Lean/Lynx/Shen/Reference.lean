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

end Lynx.Shen
