import Lynx.Term
import Std.Tactic
import LynxTest.ProofAudit

namespace LynxTest.ShenMutualParity

open Lynx

/-- Euclidean parity of the predecessor reverses, including for negative inputs. -/
theorem predecessorParity (n : Int) :
    (n - 1) % 2 = 1 - n % 2 := by
  omega

theorem nonnegativeRemTwo (n : Int) (nonnegative : 0 ≤ n) :
    n.tmod 2 = 0 ∨ n.tmod 2 = 1 := by
  rw [Int.tmod_eq_emod_of_nonneg nonnegative]
  omega

/-- The translated workers have separate 0 and 1 clauses, and otherwise
    transfer control to the other worker at the integer predecessor. -/
theorem pairedReturns
    (odd even : Term → Except ε Term)
    (oddZero : odd (.integer 0) = .ok (.integer 0))
    (oddOne : odd (.integer 1) = .ok (.integer 1))
    (evenZero : even (.integer 0) = .ok (.integer 1))
    (evenOne : even (.integer 1) = .ok (.integer 0))
    (oddStep : ∀ n : Int, 2 ≤ n → odd (.integer n) = even (.integer (n - 1)))
    (evenStep : ∀ n : Int, 2 ≤ n → even (.integer n) = odd (.integer (n - 1))) :
    ∀ n : Nat, odd (.integer n) = .ok (.integer ((n : Int) % 2)) ∧
      even (.integer n) = .ok (.integer (1 - (n : Int) % 2)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n
      simpa using And.intro oddZero evenZero
    by_cases h1 : n = 1
    · subst n
      simpa using And.intro oddOne evenOne
    have hn : 2 ≤ n := by omega
    have prev := ih (n - 1) (by omega)
    have cast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [cast] at prev
    have hn' : (2 : Int) ≤ n := by omega
    constructor
    · rw [oddStep _ hn', prev.2]
      congr 2
      omega
    · rw [evenStep _ hn', prev.1]
      congr 2
      omega

/-- Erlang `rem` is truncated remainder, which agrees with Euclidean remainder
    for the nonnegative inputs of the original SVBench law. -/
theorem oddReturnsRem
    (odd even : Term → Except ε Term)
    (oddZero : odd (.integer 0) = .ok (.integer 0))
    (oddOne : odd (.integer 1) = .ok (.integer 1))
    (evenZero : even (.integer 0) = .ok (.integer 1))
    (evenOne : even (.integer 1) = .ok (.integer 0))
    (oddStep : ∀ n : Int, 2 ≤ n → odd (.integer n) = even (.integer (n - 1)))
    (evenStep : ∀ n : Int, 2 ≤ n → even (.integer n) = odd (.integer (n - 1)))
    (n : Int) (nonnegative : 0 ≤ n) :
    odd (.integer n) = .ok (.integer (n.tmod 2)) := by
  have result := (pairedReturns odd even oddZero oddOne evenZero evenOne oddStep evenStep n.toNat).1
  rw [Int.toNat_of_nonneg nonnegative] at result
  simpa [Int.tmod_eq_emod_of_nonneg nonnegative] using result

end LynxTest.ShenMutualParity

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenMutualParity.predecessorParity
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenMutualParity.nonnegativeRemTwo
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenMutualParity.pairedReturns
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenMutualParity.oddReturnsRem
