import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import LynxTest.Fixtures.SelfRoundtripJson
import Lynx.Shen.SingleRootReaches

namespace LynxTest.ShenSingleRootReaches

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReaches

private def initial (message pattern result : String) : Config :=
  reference (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
    .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
private def target (name : String) (value : Value) : Bool := decide (value = .atom name)

/-- A terminal witness for the captured fixture proves its actual generated
Result can reach the requested outcome, via `Lynx.reachable`. -/
theorem fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact witness_reaches "hello" "hello" "hello" 5 (target "hello") (.atom "hello")
    (by intro value h; simpa [target] using h) (by decide)

private def decodedCheck : Bool :=
  match Lynx.Shen.SingleRootJson.decode LynxTest.SelfRoundtripJson.fixture "Erlang.lynx_self_roundtrip" "run" with
  | none => false
  | some (core, code) =>
    decide (recognize core = some ("hello", "hello", "hello")) && witness 5 (reference (.live [] code [] [])) (target "hello")

/-- The witness can also be obtained from the checked decoded JSON AST, with
the generated-Result equality supplied separately. -/
theorem decoded_fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  have checked : decodedCheck = true := by decide +kernel
  unfold decodedCheck at checked
  cases decoded : Lynx.Shen.SingleRootJson.decode LynxTest.SelfRoundtripJson.fixture
      "Erlang.lynx_self_roundtrip" "run" with
  | none => simp [decoded] at checked
  | some pair =>
    rcases pair with ⟨core, code⟩
    simp only [decoded, Bool.and_eq_true, decide_eq_true_eq] at checked
    have denoted : denote core = some (translated "hello" "hello" "hello") := by simp [denote, checked.1]
    exact decoded_witness_reaches decoded (translated "hello" "hello" "hello") denoted
      5 (target "hello") (.atom "hello") (by intro value h; simpa [target] using h) checked.2

/-- A changed return value is a positive witness for a different outcome. -/
theorem changed_reaches : Lynx.reachable (translated "hello" "hello" "true") (.ok (.atom "true")) := by
  exact witness_reaches "hello" "hello" "true" 5 (target "true") (.atom "true")
    (by intro value h; simpa [target] using h) (by decide)

/-- Neither an impossible output, a cutoff nor a deadlocked receive creates a
positive witness. -/
example : witness 5 (initial "hello" "hello" "hello") (target "false") = false := by decide
example : witness 4 (initial "hello" "hello" "hello") (target "hello") = false := by decide
example : witness 8 (initial "hello" "other" "hello") (target "hello") = false := by decide

end LynxTest.ShenSingleRootReaches

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootReaches
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootReaches
  LynxTest.ProofAudit.checkDeclaration ``Lynx.reachable_of_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReaches.terminal_fragment_prefix
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReaches.fragment_terminal_source
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReaches.witness_reachable
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReaches.witness_reaches
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReaches.decoded_witness_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootReaches.fixture_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootReaches.decoded_fixture_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootReaches.changed_reaches
