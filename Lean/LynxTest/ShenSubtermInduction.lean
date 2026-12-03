import Lynx.Shen.ShenSubtermInduction
import LynxTest.ProofAudit

open Lynx Lynx.Shen Lynx.Shen.ShenSubtermInduction

-- A certificate can use the exact tail hypothesis in the cons branch.
private def tautology (value : Term) : ReturnGoal Term :=
  .implies (.returns value) (.returns value)

example (field : Field) (sibling selected : Term) :
    (tautology (plug field sibling selected)).Holds (fun _ => False) := by
  apply productListInductionSound (evaluates := fun _ => False) (context := [])
    field sibling selected
  · exact .intro (.hypothesis (by simp))
  · intro head tail
    exact .intro (.hypothesis (by simp))
  · intro value _ _
    exact .intro (.hypothesis (by simp))
  · intro _ h; exact h
  · simp

-- The tail hypothesis cannot be swapped to the sibling or another path:
-- these instances are visibly distinct, even for a proper list.
example : plug .first (.atom "sibling") .nil ≠
    plug .second (.atom "sibling") .nil := by
  simp [plug]

example : plug .first (.atom "sibling") .nil ≠
    plug .first (.atom "different") .nil := by
  simp [plug]

example : TailStep (.cons (.atom "head") .nil) .nil :=
  .tail _ _

example : ¬ TailStep (.cons (.atom "head") .nil) (.atom "head") := by
  intro step
  cases step

-- A certificate cannot turn an IH for the first field into a claim about
-- the second field, even if the proof engine can use arbitrary proof rules.
example : ¬ ReturnProof (fun _ : Term => False)
    [.returns (plug .first (.atom "sibling") .nil)]
    (.returns (plug .second (.atom "sibling") .nil)) := by
  intro proof
  have valid := proof.sound
    (returns := fun value => value = plug .first (.atom "sibling") .nil)
    (by intro _ impossible; exact False.elim impossible)
    (by intro premise member; simp only [List.mem_singleton] at member
        subst premise
        rfl)
  exact (by simp [ReturnGoal.Holds, plug] at valid)

-- The cons branch may consume its exact recursive premise.
example (field : Field) (sibling selected : Term) :
    (ReturnGoal.returns (.atom "ok") : ReturnGoal Term).Holds (fun _ => True) := by
  apply productListInductionSound
    (evaluates := fun _ : Term => True) (context := [])
    (goal := fun _ => .returns (.atom "ok")) field sibling selected
  · exact .evaluate trivial
  · intro _ _; exact .hypothesis (by simp)
  · intro _ _ _; exact .evaluate trivial
  · intro _ _; trivial
  · simp

/-- The checked `k - d` form covers every strictly smaller nonnegative index.
    Both the one-base and two-base schemes are instances of this principle. -/
private theorem integerStrongInduction (P : Int → Prop) (start : Int)
    (base : ∀ n, 0 ≤ n → n < start → P n)
    (step : ∀ k, start ≤ k → (∀ d, 0 < d → 0 ≤ k - d → P (k - d)) → P k)
    (n : Int) (nonneg : 0 ≤ n) : P n := by
  suffices ∀ k : Nat, P (k : Int) by
    simpa only [Int.toNat_of_nonneg nonneg] using this n.toNat
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases low : (k : Int) < start
    · exact base _ (by omega) low
    · apply step _ (by omega)
      intro d positive nonnegative
      have smaller : ((k : Int) - d).toNat < k := by omega
      simpa only [Int.toNat_of_nonneg nonnegative] using ih _ smaller

private theorem erlangOrderCases (left right : Term) :
    Erlang.erlang.«=</2» left right = .ok Term.true ∨
      Erlang.erlang.«=</2» left right = .ok Term.false := by
  unfold Erlang.erlang.«=</2»
  split <;> simp

private theorem integerRelationShift (left right offset : Int) :
    (left + offset < right + offset ↔ left < right) ∧
      (right + offset ≤ left + offset ↔ right ≤ left) := by omega

private theorem andAlso_true_inv (left right : Except Exception Term)
    (success : Lynx.Except.andAlso left right false = .ok Term.true) :
    left = .ok Term.true ∧ right = .ok Term.true := by
  cases left with
  | error e => simp at success
  | ok value =>
    cases value <;> simp [Lynx.Except.andAlso, Term.true] at success ⊢
    split at success <;> simp_all

private theorem intNonnegativeWitness (P : Int → Prop) :
    (∃ n : Int, 0 ≤ n ∧ P n) ↔ ∃ n : Nat, P (n : Int) := by
  constructor
  · rintro ⟨n, lower, h⟩
    exact ⟨n.toNat, by simpa only [Int.toNat_of_nonneg lower] using h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by omega, h⟩

private theorem subtractSmallerDecreasesSum (larger smaller : Int)
    (positive : 0 < smaller) (ordered : smaller < larger) :
    0 < larger - smaller ∧ ((larger - smaller) + smaller).toNat < (larger + smaller).toNat := by
  omega

private theorem positivePairInduction (P : Int → Int → Prop)
    (step : ∀ a b, 0 < a → 0 < b →
      (a < b → P a (b - a)) → (b < a → P (a - b) b) → P a b)
    (a b : Int) (aPositive : 0 < a) (bPositive : 0 < b) : P a b := by
  suffices ∀ n : Nat, ∀ x y : Int, 0 < x → 0 < y → (x + y).toNat = n → P x y by
    exact this _ a b aPositive bPositive rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y xPositive yPositive measure
    apply step x y xPositive yPositive
    · intro smaller
      obtain ⟨positive, decrease⟩ := subtractSmallerDecreasesSum y x xPositive smaller
      apply ih (x + (y - x)).toNat _ x (y - x) xPositive positive rfl
      simpa only [Int.add_comm, ← measure] using decrease
    · intro smaller
      obtain ⟨positive, decrease⟩ := subtractSmallerDecreasesSum x y yPositive smaller
      exact ih _ (by simpa only [measure] using decrease) (x - y) y positive yPositive rfl

private theorem lengthWitness (input value : Term)
    (ok : Erlang.erlang.«length/1» input = .ok value) :
    ∃ n : Nat, value = .integer n := by
  induction input generalizing value with
  | nil => exact ⟨0, Except.ok.inj ok.symm⟩
  | cons head tail headIH tailIH =>
    rw [Erlang.erlang.«length/1»] at ok
    generalize error : Erlang.erlang.«length/1» tail = result at ok
    cases result with
    | error e => simp at ok
    | ok result =>
      obtain ⟨n, rfl⟩ := tailIH result error
      exact ⟨n + 1, Except.ok.inj ok.symm⟩
  | _ => simp [Erlang.erlang.«length/1»] at ok

private theorem equalListLengths (left right : Term)
    (checked : (do
      let leftLength ← Erlang.erlang.«length/1» left
      let rightLength ← Erlang.erlang.«length/1» right
      Erlang.erlang.«=:=/2» leftLength rightLength) = .ok Term.true) :
    ∃ length, Erlang.erlang.«length/1» left = .ok length ∧
      Erlang.erlang.«length/1» right = .ok length := by
  generalize eLeft : Erlang.erlang.«length/1» left = l at checked ⊢
  generalize eRight : Erlang.erlang.«length/1» right = r at checked ⊢
  cases l <;> cases r <;> simp at checked
  rename_i a b
  obtain ⟨x, rfl⟩ := lengthWitness left a eLeft
  obtain ⟨y, rfl⟩ := lengthWitness right b eRight
  rw [Erlang.erlang.«=:=/2_integers»] at checked
  split at checked <;> simp_all

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``erlangOrderCases
  LynxTest.ProofAudit.checkDeclaration ``integerRelationShift
  LynxTest.ProofAudit.checkDeclaration ``andAlso_true_inv
  LynxTest.ProofAudit.checkDeclaration ``intNonnegativeWitness
  LynxTest.ProofAudit.checkDeclaration ``subtractSmallerDecreasesSum
  LynxTest.ProofAudit.checkDeclaration ``positivePairInduction
  LynxTest.ProofAudit.checkDeclaration ``equalListLengths
  LynxTest.ProofAudit.checkDeclaration ``integerStrongInduction
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ShenSubtermInduction
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenSubtermInduction.tailStep_decreases
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenSubtermInduction.productListInductionSound
