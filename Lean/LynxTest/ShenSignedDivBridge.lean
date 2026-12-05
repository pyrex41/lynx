import Lynx.Modules.Erlang.erlang.Guards
import Std.Tactic
import LynxTest.ProofAudit

namespace LynxTest.ShenSignedDivBridge

open Lynx

/-- The adjustment made by the installed Integer.floor_div and Integer.mod
    implementations to Erlang's truncating quotient and remainder.  The
    original law assumes integer operands and a nonzero divisor, but does not
    restrict either sign. -/
theorem signedAdjustment (a b : Int) (nonzero : b ≠ 0) :
    (if (a < 0) != (b < 0) ∧ a.tmod b ≠ 0 then a.tdiv b - 1 else a.tdiv b) =
      a.fdiv b ∧
    (if a.tmod b * b < 0 then a.tmod b + b else a.tmod b) = a.fmod b := by
  have divisible : b ∣ a ↔ a.tmod b = 0 := Int.dvd_iff_tmod_eq_zero
  have sign : b.sign = if b < 0 then -1 else 1 := by
    by_cases negative : b < 0
    · simp [negative, Int.sign_eq_neg_one_of_neg negative]
    · simp [negative, Int.sign_eq_one_of_pos (show 0 < b by omega)]
  constructor
  · by_cases an : a < 0 <;> by_cases bn : b < 0 <;> by_cases zero : a.tmod b = 0 <;>
      simp [Int.fdiv_eq_tdiv, divisible, an, bn, zero, sign,
        show (0 ≤ a) ↔ ¬ a < 0 by omega, show (0 ≤ b) ↔ ¬ b < 0 by omega]
  · by_cases aSign : 0 ≤ a
    · have remSign := Int.tmod_nonneg b aSign
      by_cases bSign : 0 ≤ b
      · have product : ¬ a.tmod b * b < 0 := by
          have := Int.mul_nonneg remSign bSign
          omega
        simp [Int.fmod_eq_tmod, aSign, bSign, product]
      · have bNeg : b < 0 := by omega
        by_cases zero : a.tmod b = 0
        · simp [Int.fmod_eq_tmod, zero, divisible]
        · have product : a.tmod b * b < 0 := Int.mul_neg_of_pos_of_neg (by omega) bNeg
          simp [Int.fmod_eq_tmod, aSign, bSign, zero, divisible, product]
    · have remSign : a.tmod b ≤ 0 := by
        have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
        simpa using this
      by_cases bSign : 0 ≤ b
      · have bPos : 0 < b := by omega
        by_cases zero : a.tmod b = 0
        · simp [Int.fmod_eq_tmod, zero, divisible]
        · have product : a.tmod b * b < 0 := Int.mul_neg_of_neg_of_pos (by omega) bPos
          simp [Int.fmod_eq_tmod, aSign, bSign, zero, divisible, product,
            Int.natAbs_of_nonneg bSign]
      · have product : ¬ a.tmod b * b < 0 := by
          have := Int.mul_nonneg_of_nonpos_of_nonpos remSign (show b ≤ 0 by omega)
          omega
        simp [Int.fmod_eq_tmod, aSign, bSign, product, Int.toNat_eq_zero.mpr (by omega : b ≤ 0)]

/-- Exact Erlang results, with the floor-division and modulo adjustment above. -/
theorem erlangResults (a b : Int) (nonzero : b ≠ 0) :
    Erlang.erlang.«div/2» (.integer a) (.integer b) = .ok (.integer (a.tdiv b)) ∧
    Erlang.erlang.«rem/2» (.integer a) (.integer b) = .ok (.integer (a.tmod b)) ∧
    (if (a < 0) != (b < 0) ∧ a.tmod b ≠ 0 then a.tdiv b - 1 else a.tdiv b) =
      a.fdiv b ∧
    (if a.tmod b * b < 0 then a.tmod b + b else a.tmod b) = a.fmod b := by
  exact ⟨Erlang.erlang.«div/2_integers» a b nonzero,
    Erlang.erlang.«rem/2_integers» a b nonzero, signedAdjustment a b nonzero⟩

/-- The checker may cancel an exactly matching factor under a nonzero proof;
    truncation gives the same result in both signs and either operand order. -/
theorem exactProduct (count step : Int) (nonzero : step ≠ 0) :
    Erlang.erlang.«div/2» (.integer (count * step)) (.integer step) = .ok (.integer count) ∧
    Erlang.erlang.«div/2» (.integer (step * count)) (.integer step) = .ok (.integer count) := by
  constructor
  · rw [Erlang.erlang.«div/2_integers» _ _ nonzero, Int.mul_tdiv_cancel _ nonzero]
  · rw [Erlang.erlang.«div/2_integers» _ _ nonzero, Int.mul_tdiv_cancel_left _ nonzero]

/-- The symbolic reconstruction rule uses the same operands for both operations. -/
theorem truncatingReconstruction (a b : Int) (nonzero : b ≠ 0) :
    Erlang.erlang.«div/2» (.integer a) (.integer b) = .ok (.integer (a.tdiv b)) ∧
    Erlang.erlang.«rem/2» (.integer a) (.integer b) = .ok (.integer (a.tmod b)) ∧
    a.tmod b + a.tdiv b * b = a := by
  exact ⟨Erlang.erlang.«div/2_integers» a b nonzero,
    Erlang.erlang.«rem/2_integers» a b nonzero, Int.tmod_add_tdiv_mul a b⟩

/-- Sign and strict divisor-relative bounds used for a checked remainder. -/
theorem truncatingRemainderBounds (a b : Int) :
    (0 ≤ a → 0 ≤ a.tmod b) ∧
    (a ≤ 0 → a.tmod b ≤ 0) ∧
    (0 < b → a.tmod b < b) ∧
    (b < 0 → b < a.tmod b) := by
  refine ⟨Int.tmod_nonneg b, ?_, Int.tmod_lt_of_pos a, ?_⟩
  · intro ha
    have h := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    simpa using h
  · intro hb
    have h := Int.lt_tmod_of_pos a (show 0 < -b by omega)
    simpa using h

/-- Nonnegative truncating division has the same cut as the scaled dividend. -/
theorem positiveDivisorCut (a b cut : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    (a.tdiv b < cut ↔ a < cut * b) ∧
    (cut ≤ a.tdiv b ↔ cut * b ≤ a) := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha]
  exact ⟨Int.ediv_lt_iff_lt_mul hb, Int.le_ediv_iff_mul_le hb⟩

/-- Truncation may yield zero, so opposite signs imply nonpositivity, not negativity. -/
theorem truncatingQuotientSigns (a b : Int) :
    (0 ≤ a → 0 ≤ b → 0 ≤ a.tdiv b) ∧
    (a ≤ 0 → b ≤ 0 → 0 ≤ a.tdiv b) ∧
    (0 ≤ a → b ≤ 0 → a.tdiv b ≤ 0) ∧
    (a ≤ 0 → 0 ≤ b → a.tdiv b ≤ 0) := by
  refine ⟨Int.tdiv_nonneg, Int.tdiv_nonneg_of_nonpos_of_nonpos,
    Int.tdiv_nonpos_of_nonneg_of_nonpos, ?_⟩
  intro ha hb
  have h := Int.tdiv_nonneg (show 0 ≤ -a by omega) hb
  simpa using (show -((-a).tdiv b) ≤ 0 by omega)

theorem additiveCancellation (base value : Int) :
    (base + -value) + value = base ∧
    value + (base + -value) = base ∧
    (base + value) + -value = base ∧
    -value + (base + value) = base := by omega

theorem adjustedReconstruction (a b : Int) :
    (a.tdiv b - 1) * b + (a.tmod b + b) = a := by
  have h := Int.tmod_add_tdiv_mul a b
  simp only [Int.sub_mul, Int.one_mul]
  omega

theorem exactReconstruction (a b : Int) (h : a.tmod b = 0) :
    a.tdiv b * b = a := by
  have reconstruct := Int.tmod_add_tdiv_mul a b
  omega

theorem remainderCutExhaustive (a b cut : Int) :
    a.tmod b < cut ∨ cut ≤ a.tmod b := by omega

theorem sequenceCountPositiveStep (first last step : Int)
    (direction : 0 < step) (guard : first - step ≤ last) :
    0 ≤ (last - first + step).tdiv step :=
  Int.tdiv_nonneg (by omega) (by omega)

theorem sequenceCountNegativeStep (first last step : Int)
    (direction : step < 0) (guard : last ≤ first - step) :
    0 ≤ (last - first + step).tdiv step :=
  Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sequenceSpare (count index : Int) (inRange : index < count) :
    0 ≤ count - index - 1 ∧ index + (count - index - 1) + 1 = count := by
  omega

theorem shiftedDifferenceCuts (value difference offset constant limit cut : Int)
    (lower : limit ≤ difference) :
    (value - offset = difference - constant → cut ≤ limit + offset - constant → cut ≤ value) ∧
    (value - offset = -(difference - constant) → -limit + offset + constant < cut → value < cut) := by
  omega

theorem sequenceWorkerValue (first step count index : Int) :
    step * (count - 1) + first - (count - index - 1) * step =
      first + index * step := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_comm step count]
  omega

/-- A multiple of the divisor preserves signed remainder if the two
dividends are on the same side of zero. -/
theorem tmodShift (value multiple divisor : Int)
    (sameSide : (0 ≤ value ∧ 0 ≤ value + multiple * divisor) ∨
      (value < 0 ∧ value + multiple * divisor < 0)) :
    (value + multiple * divisor).tmod divisor = value.tmod divisor := by
  rcases sameSide with ⟨before, after⟩ | ⟨before, after⟩
  · rw [Int.tmod_eq_emod_of_nonneg after, Int.tmod_eq_emod_of_nonneg before,
      Int.add_mul_emod_self_right]
  · have neg_shift : -(value + multiple * divisor) = -value + (-multiple) * divisor := by
      rw [Int.neg_mul]
      omega
    have same : (-(value + multiple * divisor)).tmod divisor = (-value).tmod divisor := by
      rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega),
        neg_shift, Int.add_mul_emod_self_right]
    simpa only [Int.neg_tmod, Int.neg_inj] using same

/-- Crossing zero changes Erlang's truncating remainder. -/
theorem tmodShift400_crossesZero :
    ((-1 : Int) + 400).tmod 400 ≠ (-1 : Int).tmod 400 := by decide

theorem tdivShiftNonnegative (value multiple divisor : Int)
    (nonzero : divisor ≠ 0) (before : 0 ≤ value) (after : 0 ≤ value + multiple * divisor) :
    (value + multiple * divisor).tdiv divisor = value.tdiv divisor + multiple := by
  rw [Int.tdiv_eq_ediv_of_nonneg after, Int.tdiv_eq_ediv_of_nonneg before,
    Int.add_mul_ediv_right _ _ nonzero]

theorem tdivShiftCrossesZero :
    ((1 : Int) + 4).tdiv 4 - 2 ≠ ((1 : Int) - 4).tdiv 4 := by decide

theorem negatedTruncatingDivision (a b : Int) :
    (-a).tdiv b = -(a.tdiv b) ∧ (-a).tmod b = -(a.tmod b) := by
  simp

theorem negatedOffset (a offset : Int) :
    -(a + offset) = -a + -offset := by omega

theorem adjustedRemainderBounds (a b : Int) :
    (0 < b → a.tmod b < 0 → 0 < a.tmod b + b ∧ a.tmod b + b < b) ∧
    (b < 0 → 0 < a.tmod b → a.tmod b + b < 0 ∧ b < a.tmod b + b) := by
  constructor
  · intro hb hr
    have h := Int.lt_tmod_of_pos a hb
    omega
  · intro hb hr
    have h := Int.tmod_lt_of_pos a (show 0 < -b by omega)
    simp only [Int.tmod_neg] at h
    omega

end LynxTest.ShenSignedDivBridge

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.signedAdjustment
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.erlangResults
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.tmodShift
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.tmodShift400_crossesZero
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.tdivShiftNonnegative
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.tdivShiftCrossesZero
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.exactProduct
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.truncatingReconstruction
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.truncatingRemainderBounds
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.positiveDivisorCut
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.truncatingQuotientSigns
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.additiveCancellation
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.adjustedReconstruction
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.exactReconstruction
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.remainderCutExhaustive
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.sequenceCountPositiveStep
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.sequenceCountNegativeStep
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.sequenceSpare
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.shiftedDifferenceCuts
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.sequenceWorkerValue
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.negatedTruncatingDivision
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.negatedOffset
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.adjustedRemainderBounds
