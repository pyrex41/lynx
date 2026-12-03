module

public import Lynx.Shen.Reference

namespace Lynx.Shen.ShenSubtermInduction

/-- A one-level path into a two-field Erlang tuple. The unselected field is
frozen for the entire induction, including the induction hypothesis. -/
public inductive Field where
  | first
  | second
  deriving DecidableEq

@[expose] public def plug (field : Field) (frozen selected : Term) : Term :=
  match field with
  | .first => .tuple #[selected, frozen]
  | .second => .tuple #[frozen, selected]

/-- The selected field descends from a cons to its exact tail. This says
nothing about a different field or a different tuple context. -/
public inductive TailStep : Term → Term → Prop where
  | tail (head tail : Term) : TailStep (.cons head tail) tail

public theorem tailStep_decreases {before after : Term} (step : TailStep before after) :
    sizeOf after < sizeOf before := by
  cases step
  simp_wf
  omega

/-- Certificate-level soundness for the narrow product path. The recursive
premise is available only in the cons branch and is specialized to the exact
tail, same field, same frozen sibling, and same surrounding goal. The other
branch covers every non-cons, non-nil Erlang term, including improper tails. -/
public theorem productListInductionSound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : Term → ReturnGoal Atom}
    (field : Field) (frozen selected : Term)
    (nil : ReturnProof evaluates context (goal (plug field frozen .nil)))
    (cons : ∀ head tail, ReturnProof evaluates
      (goal (plug field frozen tail) :: context)
      (goal (plug field frozen (.cons head tail))))
    (other : ∀ value, value ≠ .nil → (∀ head tail, value ≠ .cons head tail) →
      ReturnProof evaluates context (goal (plug field frozen value)))
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    (goal (plug field frozen selected)).Holds returns :=
  ReturnProof.listInductionSound selected nil cons other evaluationSound assumptions

end Lynx.Shen.ShenSubtermInduction
