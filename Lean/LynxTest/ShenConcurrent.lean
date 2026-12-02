import LynxTest.ProofAudit
import Lynx.Shen.ConcurrentReference

namespace LynxTest.ShenConcurrent

open Lynx.Shen.ConcurrentReference

private def race : Machine Nat Bool String where
  finished state := state == 1
  steps state := if state == 0 then [.step true 1, .step false 1, .unsupported "unknown"] else []

example : Outcome.terminal 1 [true] ∈ explore race 1 0 [] := by decide
example : Outcome.terminal 1 [false] ∈ explore race 1 0 [] := by decide
example : Outcome.blocked "unknown" [] ∈ explore race 1 0 [] := by decide
example : Outcome.cutoff 0 [] ∈ explore race 0 0 [] := by decide
example : Outcome.deadlock 2 [] ∈ explore race 1 2 [] := by decide
example : Outcome.terminal 1 [true] ∉ explore race 0 0 [] := by decide

example : Derives race 1 0 [] (.terminal 1 [true]) :=
  (explore_iff_derives race 1 0 [] (.terminal 1 [true])).mp (by decide)

end LynxTest.ShenConcurrent

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ConcurrentReference
  LynxTest.ProofAudit.checkModule `LynxTest.ShenConcurrent
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ConcurrentReference.explore_iff_derives
    #[``propext, ``Quot.sound]
