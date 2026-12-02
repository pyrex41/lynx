module

public import Lynx.Modules.Erlang.erlang.Guards
import Lynx.Term.FiniteFloat

namespace Lynx.Shen.FloatBounds

open Lynx Erlang.erlang

private theorem compareFlags (a b : Rat) (le : a ≤ b) :
    (compareOfLessAndEq a b).isLE = true ∧
      (compareOfLessAndEq a b).isGT = false ∧
      (compareOfLessAndEq b a).isGE = true ∧
      (compareOfLessAndEq b a).isLT = false := by
  rcases Rat.le_iff_lt_or_eq.mp le with lt | eq
  · have reverseNotLt : ¬ b < a := Rat.not_lt.mpr le
    have reverseNotEq : b ≠ a := fun eq => Rat.lt_irrefl (eq ▸ lt)
    simp [compareOfLessAndEq, lt, reverseNotLt, reverseNotEq]
  · subst b
    simp [compareOfLessAndEq, Rat.lt_irrefl]

/-- Every finite binary64 encoding lies between the two finite endpoints.
The eight comparisons are precisely the symbolic evaluator's endpoint rules. -/
public theorem endpointComparisons (value : Term.FiniteFloat) :
    let minimum := Term.float ⟨true, 2046, 4503599627370495⟩
    let maximum := Term.float ⟨false, 2046, 4503599627370495⟩
    let operand := Term.float value
    «=</2» minimum operand = .ok Term.true ∧
      «>/2» minimum operand = .ok Term.false ∧
      «>=/2» operand minimum = .ok Term.true ∧
      «</2» operand minimum = .ok Term.false ∧
      «=</2» operand maximum = .ok Term.true ∧
      «>/2» operand maximum = .ok Term.false ∧
      «>=/2» maximum operand = .ok Term.true ∧
      «</2» maximum operand = .ok Term.false := by
  have two_zpow_mono (a b : Int) (h : a ≤ b) :
      (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
    have one_le (n : Nat) : (1 : Rat) ≤ (2 : Rat) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Rat.pow_succ]
        exact Rat.le_trans (by decide : (1 : Rat) ≤ 2)
          (by simpa using Rat.mul_le_mul_of_nonneg_right ih (by decide : (0 : Rat) ≤ 2))
    have exponent : b = a + ((b - a).toNat : Int) := by omega
    rw [exponent, Rat.zpow_add (by decide), Rat.zpow_natCast]
    simpa using Rat.mul_le_mul_of_nonneg_left (one_le (b - a).toNat)
      (Rat.zpow_nonneg (n := a) (by decide : (0 : Rat) ≤ 2))
  let maximum : Rat := (9007199254740991 : Rat) * (2 : Rat) ^ (971 : Int)
  have magnitude_bounds (value : Lynx.Term.FiniteFloat) :
      0 ≤ value.magnitude ∧ value.magnitude ≤ maximum := by
    have product (n : Nat) (e : Int) (hn : n ≤ 9007199254740991) (he : e ≤ 971) :
        0 ≤ (n : Rat) * (2 : Rat) ^ e ∧
        (n : Rat) * (2 : Rat) ^ e ≤ maximum := by
      have nonnegative : (0 : Rat) ≤ (2 : Rat) ^ e := Rat.zpow_nonneg (by decide)
      refine ⟨Rat.mul_nonneg Rat.natCast_nonneg nonnegative, ?_⟩
      exact Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn) nonnegative)
        (Rat.mul_le_mul_of_nonneg_left (two_zpow_mono e 971 he) (by decide))
    have frac := value.fraction.isLt
    have exp := value.exponent.isLt
    unfold Lynx.Term.FiniteFloat.magnitude
    split
    · split
      · exact ⟨Rat.le_refl, Rat.mul_nonneg (by decide) (Rat.zpow_nonneg (by decide))⟩
      · exact product value.fraction.val (-1074) (by omega) (by decide)
    · exact product (2 ^ 52 + value.fraction.val) (value.exponent.val - 1075) (by omega) (by omega)
  have bounds (value : Lynx.Term.FiniteFloat) :
      -maximum ≤ value.toRat ∧ value.toRat ≤ maximum := by
    obtain ⟨nonnegative, upper⟩ := magnitude_bounds value
    have bound : 0 ≤ maximum := Rat.le_trans nonnegative upper
    have negBound : -maximum ≤ 0 := by simpa using Rat.neg_le_neg bound
    have negMagnitude : -value.magnitude ≤ 0 := by simpa using Rat.neg_le_neg nonnegative
    unfold Lynx.Term.FiniteFloat.toRat
    cases value.negative <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨Rat.le_trans negBound nonnegative, upper⟩
    · exact ⟨Rat.neg_le_neg upper, Rat.le_trans negMagnitude bound⟩
  obtain ⟨lower, upper⟩ := bounds value
  change (Term.FiniteFloat.toRat ⟨true, 2046, 4503599627370495⟩) ≤ value.toRat at lower
  change value.toRat ≤ (Term.FiniteFloat.toRat ⟨false, 2046, 4503599627370495⟩) at upper
  obtain ⟨lowerLE, lowerGT, lowerGE, lowerLT⟩ := compareFlags _ _ lower
  obtain ⟨upperLE, upperGT, upperGE, upperLT⟩ := compareFlags _ _ upper
  simp [«=</2», «>/2», «>=/2», «</2», Term.compare_floats,
    lowerLE, lowerGT, lowerGE, lowerLT, upperLE, upperGT, upperGE, upperLT]

/-- In quarter-significand units, testing whether a candidate rounds to
the center is equivalent to comparing it against the two midpoints.
The gap to the predecessor can halve at a normal power of two. -/
public theorem midpointWindow (significand candidate lowerGap : Int) (ties : Bool)
    (gap : lowerGap = 1 ∨ lowerGap = 2) :
    let center := 4 * significand
    let previous := center - 2 * lowerGap
    let next := center + 4
    let distance := fun endpoint => max (candidate - endpoint) (endpoint - candidate)
    ((distance center < distance previous ∨ (ties = true ∧ distance center = distance previous)) ∧
      (distance center < distance next ∨ (ties = true ∧ distance center = distance next))) ↔
      ((center - lowerGap < candidate ∨ (ties = true ∧ center - lowerGap = candidate)) ∧
        (candidate < center + 2 ∨ (ties = true ∧ candidate = center + 2))) := by
  rcases gap with gap | gap <;> subst lowerGap <;> cases ties <;> simp <;> omega

end Lynx.Shen.FloatBounds
