import Lynx
import Lynx.Runner.Elab
import Lynx.Modules.Erlang.erlang
import Lynx.Shen.IntegerSign
import LynxTest.ProofAudit

namespace LynxTest.ShenSignedAddition

/- The worker below is the unchanged translation of addition/2 from
   examples/svbench/recursive/addition.exs (LYNX_DEBUG=lean). -/
set_option «match».ignoreUnusedAlts true in
def «addition/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | «_v_m@1», Lynx.Term.integer 0 => pure «_v_m@1»
  | _0, _1 =>
    (fun {lynxValue : Type}
          (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
          (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
        lynxBody lynxNext)
      (fun lynxMatchNext =>
        match _0, _1 with
        | «_v_m@1», «_v_n@1» =>
          Lynx.Except.guard (Erlang.erlang.«>/2» «_v_n@1» (Lynx.Term.integer 0))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» «_v_m@1» (Lynx.Term.integer 1)
              let _2 ← Erlang.erlang.«-/2» «_v_n@1» (Lynx.Term.integer 1)
              «addition/2» _3 _2)
            lynxMatchNext)
      (fun (_ : Unit) =>
        match _0, _1 with
        | «_v_m@1», «_v_n@1» => do
          let _5 ← Erlang.erlang.«-/2» «_v_m@1» (Lynx.Term.integer 1)
          let _4 ← Erlang.erlang.«+/2» «_v_n@1» (Lynx.Term.integer 1)
          «addition/2» _5 _4)
partial_fixpoint

/-- Proposed negative-side counterpart of nonnegativeInduction. Its step
    is justified by strict descent of the natural measure (-index).toNat. -/
theorem nonpositiveInduction (predicate : Int → Prop) (base : predicate 0)
    (step : ∀ index, index < 0 →
      (∀ increment, 0 < increment → index + increment ≤ 0 →
        predicate (index + increment)) → predicate index) :
    ∀ index, index ≤ 0 → predicate index := by
  have natural (k : Nat) : predicate (-(k : Int)) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases zero : k = 0
      · subst k
        simpa using base
      · apply step (-(k : Int)) (by omega)
        intro increment positive within
        have nonneg : 0 ≤ (k : Int) - increment := by omega
        have smaller : ((k : Int) - increment).toNat < k := by omega
        have h := ih _ smaller
        simp only [Int.toNat_of_nonneg nonneg] at h
        have eq : -((k : Int) - increment) = -(k : Int) + increment := by omega
        simpa only [eq] using h
  intro index nonpositive
  have h := natural (-index).toNat
  simpa [show (((-index).toNat : Nat) : Int) = -index by omega] using h

theorem worker_nonnegative (n : Int) (nonnegative : 0 ≤ n) :
    ∀ m : Int, «addition/2» (.integer m) (.integer n) = .ok (.integer (m + n)) := by
  apply Lynx.Shen.IntegerSign.nonnegativeInduction
    (fun n => ∀ m : Int, «addition/2» (.integer m) (.integer n) = .ok (.integer (m + n))) ?_ ?_ n nonnegative
  · intro m
    rw [«addition/2».eq_def]
    simp
  · intro n positive ih m
    rw [«addition/2».eq_def]
    have returned := ih 1 (by omega) (by omega) (m + 1)
    split <;> simp_all <;> omega

theorem worker_nonpositive (n : Int) (nonpositive : n ≤ 0) :
    ∀ m : Int, «addition/2» (.integer m) (.integer n) = .ok (.integer (m + n)) := by
  apply nonpositiveInduction
    (fun n => ∀ m : Int, «addition/2» (.integer m) (.integer n) = .ok (.integer (m + n))) ?_ ?_ n nonpositive
  · intro m
    rw [«addition/2».eq_def]
    simp
  · intro n negative ih m
    rw [«addition/2».eq_def]
    have returned := ih 1 (by omega) (by omega) (m - 1)
    split <;> simp_all [show ¬ 0 < n by omega] <;> omega

theorem worker (m n : Int) :
    «addition/2» (.integer m) (.integer n) = .ok (.integer (m + n)) := by
  by_cases cut : 0 ≤ n
  · exact worker_nonnegative n cut m
  · exact worker_nonpositive n (by omega) m

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``nonpositiveInduction
  LynxTest.ProofAudit.checkDeclaration ``worker_nonnegative
  LynxTest.ProofAudit.checkDeclaration ``worker_nonpositive
  LynxTest.ProofAudit.checkDeclaration ``worker

end LynxTest.ShenSignedAddition
