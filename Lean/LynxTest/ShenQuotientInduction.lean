import Lean
import LynxTest.ProofAudit

namespace LynxTest.ShenQuotientInduction

/-- Strong induction on magnitude, with a fixed positive divisor. -/
theorem quotientInduction (b : Int) (hb : 2 ≤ b) (P : Int → Prop)
    (zero : P 0) (step : ∀ n : Int, n ≠ 0 → P (n.tdiv b) → P n) : ∀ n, P n := by
  intro n
  have run (m : Nat) (n : Int) (hm : n.natAbs = m) : P n := by
    induction m using Nat.strongRecOn generalizing n with
    | ind m ih =>
      by_cases hn : n = 0
      · simpa [hn] using zero
      · apply step n hn
        apply ih (n.tdiv b).natAbs _ (n.tdiv b) rfl
        rw [Int.natAbs_tdiv, hm]
        exact Nat.div_lt_self (by omega) (by omega)
  exact run n.natAbs n rfl

theorem quotientInductionSplit (b : Int) (hb : 2 ≤ b) (P : Int → Prop)
    (zero : P 0)
    (negative : ∀ n : Int, n < 0 → P (n.tdiv b) → P n)
    (positive : ∀ n : Int, 0 < n → P (n.tdiv b) → P n) : ∀ n, P n :=
  quotientInduction b hb P zero (fun n hn ih => by
    by_cases h : n < 0
    · exact negative n h ih
    · exact positive n (by omega) ih)

/-- Worker interface for the digit roundtrip. The equations must be derived
from the translated workers before this invariant can prove an original law. -/
theorem digitsWorker (b : Int) (hb : 2 ≤ b)
    (digits : Int → List Int → List Int)
    (undigits : List Int → Int → Int)
    (dz : ∀ xs, digits 0 xs = xs)
    (ds : ∀ n xs, n ≠ 0 → digits n xs = digits (n.tdiv b) (n.tmod b :: xs))
    (us : ∀ r xs a, -b < r → r < b → undigits (r :: xs) a = undigits xs (a*b+r)) :
    ∀ n xs, ∃ k : Int, ∀ a, undigits (digits n xs) a = undigits xs (a*k+n) := by
  apply quotientInduction b hb
  · intro xs
    exact ⟨1, fun a => by simp [dz]⟩
  · intro n hn ih xs
    obtain ⟨k, h⟩ := ih (n.tmod b :: xs)
    refine ⟨k*b, fun a => ?_⟩
    rw [ds n xs hn, h, us _ _ _ (Int.lt_tmod_of_pos _ (by omega)) (Int.tmod_lt_of_pos _ (by omega))]
    have hdivision := Int.tmod_add_tdiv_mul n b
    congr 1
    grind only

example : ¬ ((7 : Int).tdiv 1).natAbs < (7 : Int).natAbs := by decide
example : ¬ ((7 : Int).tdiv (-1)).natAbs < (7 : Int).natAbs := by decide
example : ¬ ((0 : Int).tdiv 2).natAbs < (0 : Int).natAbs := by decide

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``quotientInduction
  LynxTest.ProofAudit.checkDeclaration ``quotientInductionSplit
  LynxTest.ProofAudit.checkDeclaration ``digitsWorker

end LynxTest.ShenQuotientInduction
