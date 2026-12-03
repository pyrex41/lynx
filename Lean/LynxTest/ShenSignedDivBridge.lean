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

end LynxTest.ShenSignedDivBridge

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.signedAdjustment
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.erlangResults
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.exactProduct
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSignedDivBridge.truncatingReconstruction
