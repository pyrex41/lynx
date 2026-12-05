import LynxTest.ShenSignedDivBridge
import LynxTest.ProofAudit

namespace CalendarRadix

theorem upperSum (a b u v : Int) (ha : a ≤ u) (hb : b ≤ v) : a + b ≤ u + v := by omega

theorem upperScale (a u d : Int) (ha : a ≤ u) (hd : 0 ≤ d) : a * d ≤ u * d :=
  Int.mul_le_mul_of_nonneg_right ha hd

theorem upperCut (a d cut : Int) (ha : a < d) (h : d - 1 < cut) : a < cut := by omega

theorem remainderIdentity (a d : Int) (ha : 0 ≤ a) (hd : a < d) : a.tmod d = a := by
  rw [Int.tmod_eq_emod_of_nonneg ha, Int.emod_eq_of_lt ha hd]

theorem radix (q r d : Int) (hq : 0 ≤ q) (hr : 0 ≤ r) (hrd : r < d) :
    (q * d + r).tdiv d = q ∧ (q * d + r).tmod d = r := by
  have hd : 0 < d := by omega
  have h0 : 0 ≤ q * d + r := Int.add_nonneg (Int.mul_nonneg hq (by omega)) hr
  rw [Int.add_comm (q * d) r, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega),
    Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt hr hrd, Int.emod_eq_of_lt hr hrd, Int.zero_add]
  exact ⟨rfl, rfl⟩


end CalendarRadix

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``CalendarRadix.upperSum
  LynxTest.ProofAudit.checkDeclaration ``CalendarRadix.upperScale
  LynxTest.ProofAudit.checkDeclaration ``CalendarRadix.upperCut
  LynxTest.ProofAudit.checkDeclaration ``CalendarRadix.remainderIdentity
  LynxTest.ProofAudit.checkDeclaration ``CalendarRadix.radix
