import LynxTest.ProofAudit
import LynxTest.Fixtures.ClosedTrueGenerated
import LynxTest.ClosedReachesBinding
import Lynx.Shen.RootElapsed

/-! This checks the real frontend output against the denotation used by the
closed binding's existing replay proof. It does not identify the mutated JSON
fixture with the frontend output or prove correctness of the frontend. -/
namespace LynxTest.ClosedTrueGeneratedAudit

open Lynx.Shen.SingleRootCore

/-- The generated helper equals the binding's denotation for dispatchers
with enough depth to enter the receive. -/
theorem generated_result (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Erlang.lynx_closed_true_generated.«run/0» dispatch = translated "true" "true" "true" := by
  cases dispatch with
  | mk pure call resolve depth =>
    cases depth with
    | none => simp at inner
    | some next =>
      simp [Erlang.lynx_closed_true_generated.«run/0», Erlang.erlang.«self/0»,
        Erlang.erlang.«send/2», Lynx.Result.receiveWith, Lynx.ReceiveTimeout.ofTerm,
        Lynx.Result.bind, translated, get, getThe, MonadStateOf.get, Bind.bind]
      funext env
      congr 2
      funext env message
      cases message with
      | atom name => by_cases h : name = "true" <;> simp [h]
      | _ => rfl

/-- The existing binding replay consequently reaches true for the generated
helper, not merely for the hand-written denotation. -/
theorem generated_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_closed_true_generated.«run/0» dispatch)
      (.ok (.atom "true")) := by
  rw [generated_result dispatch inner]
  exact LynxTest.ClosedReachesBinding.decoded_reaches

theorem generated_expects (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.concurrent (Erlang.lynx_closed_true_generated.«run/0» dispatch)
      (.ok (.atom "true")) := by
  rw [generated_result dispatch inner]
  exact Lynx.Shen.RootElapsed.matching_concurrent "true" "true"

end LynxTest.ClosedTrueGeneratedAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ClosedTrueGeneratedAudit
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ClosedTrueGeneratedAudit.generated_result
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ClosedTrueGeneratedAudit.generated_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ClosedTrueGeneratedAudit.generated_expects
