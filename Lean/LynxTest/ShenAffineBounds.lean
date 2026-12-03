import Lean
import LynxTest.ProofAudit

/-! A mathematical model of lower-bound propagation, not a proof of the Shen
implementation or of its signed-decimal parser. Facts are assumed checked.
The alternative computes a best bound once per variable occurrence rather
than recursively trying every context bound at every sum node. -/
namespace LynxTest.ShenAffineBounds

inductive Expr where
  | lit (value : Int)
  | var (name : Nat)
  | add (left right : Expr)
  deriving Repr

def eval (ρ : Nat → Int) : Expr → Int
  | .lit n => n
  | .var x => ρ x
  | .add l r => eval ρ l + eval ρ r

/-- A context contains only established lower bounds. -/
def Valid (ρ : Nat → Int) (facts : List (Nat × Int)) : Prop :=
  ∀ x n, (x, n) ∈ facts → n ≤ ρ x

/-- Keep the maximum of all bounds for this variable. -/
def best (x : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (y, n) :: rest =>
    let tail := best x rest
    if x = y then
      some (match tail with | none => n | some m => max n m)
    else tail

theorem best_sound (ρ : Nat → Int) (facts : List (Nat × Int))
    (valid : Valid ρ facts) (x : Nat) :
    ∀ n, best x facts = some n → n ≤ ρ x := by
  induction facts with
  | nil => simp [best]
  | cons p rest ih =>
    rcases p with ⟨y, k⟩
    have tailValid : Valid ρ rest := by
      intro a b h
      exact valid a b (by simp [h])
    intro n h
    simp only [best] at h
    split at h
    next eq =>
      subst y
      have hk : k ≤ ρ x := valid x k (by simp)
      cases hb : best x rest with
      | none => simp [hb] at h; subst n; exact hk
      | some b =>
        simp [hb] at h
        subst n
        exact Int.max_le.mpr ⟨hk, ih tailValid b hb⟩
    next _ => exact ih tailValid n h

theorem best_exists (x : Nat) (facts : List (Nat × Int)) (n : Int)
    (member : (x, n) ∈ facts) : ∃ b, best x facts = some b := by
  induction facts with
  | nil => simp at member
  | cons p rest ih =>
    rcases p with ⟨y, k⟩
    simp only [List.mem_cons] at member
    simp only [best]
    split
    · cases best x rest <;> simp
    · rcases member with head | tail
      · cases head
        contradiction
      · exact ih tail

/-- When a result exists it dominates every supplied bound for that name. -/
theorem best_dominates (x : Nat) (facts : List (Nat × Int)) :
    ∀ n b, (x, n) ∈ facts → best x facts = some b → n ≤ b := by
  induction facts with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨y, k⟩
    intro n b member result
    simp only [List.mem_cons] at member
    simp only [best] at result
    split at result
    next eq =>
      subst y
      cases hb : best x rest with
      | none =>
        simp [hb] at result
        subst b
        rcases member with head | tail
        · cases head; omega
        · obtain ⟨v, hv⟩ := best_exists x rest n tail
          simp [hb] at hv
      | some m =>
        simp [hb] at result
        subst b
        rcases member with head | tail
        · cases head; exact Int.le_max_left _ _
        · exact Int.le_trans (ih n m tail hb) (Int.le_max_right _ _)
    next ne =>
      rcases member with head | tail
      · cases head; exact False.elim (ne rfl)
      · exact ih n b tail result

/-- Normal form gathers literal offsets and preserves variable multiplicity. -/
def normalize : Expr → Int × List Nat
  | .lit n => (n, [])
  | .var x => (0, [x])
  | .add l r =>
    let a := normalize l
    let b := normalize r
    (a.1 + b.1, a.2 ++ b.2)

def sumVars (ρ : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => ρ x + sumVars ρ xs

theorem sumVars_append (ρ : Nat → Int) (xs ys : List Nat) :
    sumVars ρ (xs ++ ys) = sumVars ρ xs + sumVars ρ ys := by
  induction xs with
  | nil => simp [sumVars]
  | cons x xs ih => simp [sumVars, ih]; omega

theorem normalize_sound (ρ : Nat → Int) (e : Expr) :
    eval ρ e = (normalize e).1 + sumVars ρ (normalize e).2 := by
  induction e with
  | lit n => simp [eval, normalize, sumVars]
  | var x => simp [eval, normalize, sumVars]
  | add l r ihl ihr =>
    simp only [eval, normalize, sumVars_append]
    rw [ihl, ihr]
    omega

/-- Failure is conservative: no bound is claimed if any variable is unknown. -/
def sumBounds (facts : List (Nat × Int)) : List Nat → Option Int
  | [] => some 0
  | x :: xs => do
    let b ← best x facts
    let rest ← sumBounds facts xs
    some (b + rest)

theorem sumBounds_sound (ρ : Nat → Int) (facts : List (Nat × Int))
    (valid : Valid ρ facts) (xs : List Nat) :
    ∀ b, sumBounds facts xs = some b → b ≤ sumVars ρ xs := by
  induction xs with
  | nil => simp [sumBounds, sumVars]
  | cons x xs ih =>
    intro b h
    cases hx : best x facts with
    | none => simp [sumBounds, hx] at h
    | some n =>
      cases hs : sumBounds facts xs with
      | none => simp [sumBounds, hx, hs] at h
      | some m =>
        simp [sumBounds, hx, hs] at h
        subst b
        have hn := best_sound ρ facts valid x n hx
        have hm := ih m hs
        simp only [sumVars]
        omega

def lowerBound (facts : List (Nat × Int)) (e : Expr) : Option Int := do
  let bound ← sumBounds facts (normalize e).2
  some ((normalize e).1 + bound)

theorem lowerBound_sound (ρ : Nat → Int) (facts : List (Nat × Int))
    (valid : Valid ρ facts) (e : Expr) (b : Int)
    (h : lowerBound facts e = some b) : b ≤ eval ρ e := by
  cases hs : sumBounds facts (normalize e).2 with
  | none => simp [lowerBound, hs] at h
  | some n =>
    simp [lowerBound, hs] at h
    subst b
    have hn := sumBounds_sound ρ facts valid (normalize e).2 n hs
    rw [normalize_sound ρ e]
    omega

/-- The exact combined-bound rule used for a successful sum candidate. -/
theorem candidate_sound (left right cut bound : Int)
    (hl : bound ≤ left) (hr : cut - bound ≤ right) :
    cut ≤ left + right := by omega

example : lowerBound [(0, -5), (0, 3), (1, 2)]
    (.add (.lit (-4)) (.add (.var 0) (.var 1))) = some 1 := by decide

example : lowerBound [(0, 3)] (.add (.var 0) (.var 1)) = none := by decide

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.ShenAffineBounds

end LynxTest.ShenAffineBounds
