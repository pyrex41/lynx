import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import LynxTest.Fixtures.SelfRoundtripReplay
import Lynx.Shen.SingleRootPortableReplay

namespace LynxTest.ShenSingleRootPortableReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.SingleRootPortableReplay

private def initial : LocalState := .live [] [.self "$self", .send "$send" (.literal (.pid 0))
  (.literal (.atom "hello")), .receive "$receive" (.equals (.literal (.atom "hello"))),
  .returnValue (.literal (.atom "hello"))] [] []
private def trace : List Choice := LynxTest.SelfRoundtripReplay.trace

/-- Exhaust all binary branch-index sequences of a given length. -/
private def indices : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (indices n).flatMap fun rest => [0 :: rest, 1 :: rest]
private def withIndices (indexes : List Nat) : List Choice :=
  List.zipWith (fun choice index => {choice with index := index}) trace indexes

/-- For the fixture's fixed event trace, exactly one of all 32 branch-index
assignments is a valid five-step witness. This is kernel reduction. -/
theorem unique_fixture_indices :
    ((indices 5).filter fun indexes => check 5 initial (withIndices indexes) "hello").length = 1 := by decide

/-- Mutating an invalid-step leaf into continue violates the intended
control decision; this check is itself reduced by the kernel. -/
example : Lynx.Shen.ReplayDecision.eval ⟨false, true, false, true, true⟩
    (.leaf .continueStep) ≠ .invalidStep := by decide
example : Lynx.Shen.SingleRootReplayGenerated.decision ⟨false, true, false, true, true⟩ =
    .invalidStep := by rfl
example : Lynx.Shen.SingleRootReplayGenerated.decrement 0 = 0 := by rfl
example : Lynx.Shen.SingleRootReplayGenerated.decrement 4 = 3 := by rfl

/-- The shared portable trace proves the actual generated function's reaches
property through the portable-check equivalence theorem. -/
theorem fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact check_reaches "hello" "hello" "hello" 5 trace "hello" (by decide)

example : check 4 initial trace "hello" = false := by decide
example : check 5 initial trace "wrong" = false := by decide
example : check 5 initial (withIndices [1, 0, 0, 0, 0]) "hello" = false := by decide

end LynxTest.ShenSingleRootPortableReplay

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootPortableReplay
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootPortableReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.generated_decision_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.generated_decrement_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.generated_decrement_succ
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.generated_pick_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.generated_atomGoal_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.check_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootPortableReplay.check_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootPortableReplay.unique_fixture_indices
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootPortableReplay.fixture_reaches
