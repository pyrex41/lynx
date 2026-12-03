import Lynx.Shen.ReturnListLength
import Lynx.Shen.Reference
import LynxTest.ProofAudit

namespace LynxTest.ShenZipCoordinated

open Lynx Lynx.Shen Lynx.Shen.ReturnListLength

/-- Both operands are proper Erlang lists with the same length. -/
def Paired (left right : Term) : Prop :=
  ∃ xs ys : List Term, left = encode xs ∧ right = encode ys ∧ xs.length = ys.length

theorem paired_nil : Paired .nil .nil := ⟨[], [], rfl, rfl, rfl⟩

theorem paired_cons {xs ys : Term} (x y : Term) (h : Paired xs ys) :
    Paired (.cons x xs) (.cons y ys) := by
  obtain ⟨as, bs, rfl, rfl, length⟩ := h
  exact ⟨x :: as, y :: bs, rfl, rfl, by simp [length]⟩

/-- These are exactly the reachable constructor combinations under the
properness and same-length premise; in particular improper tails do not count. -/
theorem paired_cases {left right : Term} (h : Paired left right) :
    (left = .nil ∧ right = .nil) ∨
    ∃ x xs y ys, left = .cons x xs ∧ right = .cons y ys ∧ Paired xs ys := by
  obtain ⟨as, bs, rfl, rfl, length⟩ := h
  cases as with
  | nil =>
    cases bs with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons y ys => simp at length
  | cons x xs =>
    cases bs with
    | nil => simp at length
    | cons y ys =>
      exact .inr ⟨x, encode xs, y, encode ys, rfl, rfl,
        xs, ys, rfl, rfl, by simpa using length⟩

theorem nil_cons_excluded (x xs : Term) : ¬ Paired .nil (.cons x xs) := by
  intro h
  rcases paired_cases h with h | ⟨_, _, _, _, h, _, _⟩
  · cases h.2
  · cases h

theorem cons_nil_excluded (x xs : Term) : ¬ Paired (.cons x xs) .nil := by
  intro h
  rcases paired_cases h with h | ⟨_, _, _, _, _, h, _⟩
  · cases h.1
  · cases h

theorem other_left_excluded (left right : Term)
    (notNil : left ≠ .nil) (notCons : ∀ h t, left ≠ .cons h t) :
    ¬ Paired left right := by
  intro h
  rcases paired_cases h with ⟨h, _⟩ | ⟨x, xs, _, _, h, _, _⟩
  · exact notNil h
  · exact notCons x xs h

theorem other_right_excluded (left right : Term)
    (notNil : right ≠ .nil) (notCons : ∀ h t, right ≠ .cons h t) :
    ¬ Paired left right := by
  intro h
  rcases paired_cases h with ⟨_, h⟩ | ⟨_, _, y, ys, _, h, _⟩
  · exact notNil h
  · exact notCons y ys h

/-- Certificate soundness: the sole new scoped hypothesis in the cons/cons
branch is the goal at the exact pair of tails. -/
theorem coordinatedSound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : Term → Term → ReturnGoal Atom}
    (nil : ReturnProof evaluates context (goal .nil .nil))
    (cons : ∀ x xs y ys, Paired xs ys →
      ReturnProof evaluates (goal xs ys :: context) (goal (.cons x xs) (.cons y ys)))
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns)
    {left right : Term} (paired : Paired left right) :
    (goal left right).Holds returns := by
  obtain ⟨as, bs, rfl, rfl, same⟩ := paired
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact nil.sound evaluationSound assumptions
    | cons y ys => simp at same
  | cons x xs ih =>
    cases bs with
    | nil => simp at same
    | cons y ys =>
      have tails : xs.length = ys.length := by simpa using same
      have p : Paired (encode xs) (encode ys) := ⟨xs, ys, rfl, rfl, tails⟩
      apply (cons x (encode xs) y (encode ys) p).sound evaluationSound
      intro premise member
      rcases List.mem_cons.mp member with rfl | member
      · exact ih ys tails
      · exact assumptions premise member

/-- The exact returned values provide the bridge from the existing
with-list-length witnesses; no independent list or length is invented. -/
theorem paired_of_known {ε : Type} {a b : Except ε Term} {n : Nat}
    {firstA firstB : Option Term}
    (ha : Known a n firstA) (hb : Known b n firstB)
    {left right : Term} (ra : a = .ok left) (rb : b = .ok right) :
    Paired left right := by
  obtain ⟨xs, ax, alen, _⟩ := ha
  obtain ⟨ys, bys, blen, _⟩ := hb
  exact ⟨xs, ys, Except.ok.inj (ra.symm.trans ax),
    Except.ok.inj (rb.symm.trans bys), alen.trans blen.symm⟩

-- A proof cannot replace the second actual tail by a different term.
example : ¬ ReturnProof (fun _ : Term × Term => False)
    [.returns (.nil, .nil)] (.returns (.nil, .atom "wrong")) := by
  intro proof
  have h := proof.sound
    (returns := fun p => p = (.nil, .nil))
    (by intro _ impossible; exact False.elim impossible)
    (by intro premise member; simp only [List.mem_singleton] at member
        subst premise
        rfl)
  simp [ReturnGoal.Holds] at h

/- Runtime bridge proposal (not an implemented parser rule): require two
with-list-length facts at the same length, each tied to the exact `returns`
value; eliminate them into the paired witness above. Check the nil/nil and
cons/cons certificates with fresh head/tail binders, adding only the goal
instantiated at both exact tails to the latter context. Reject nil/cons,
cons/nil and non-list branches by the checked exclusions, and discharge the
tail length equality from the two predecessor lengths. Do not rewrite a
return fact or transplant an IH to a different call or tail. -/

end LynxTest.ShenZipCoordinated

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenZipCoordinated
