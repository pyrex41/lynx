import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import LynxTest.Fixtures.SelfRoundtripReplay
import Lynx.Shen.GeneratedRootReplay

namespace LynxTest.ShenGeneratedRootReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootReplay
open Lynx.Shen.GeneratedRootReplay

private def hello : Value := .atom "hello"
private def later : Value := .atom "later"
private def initial : LocalState := .live [] [.self "$self", .send "$send" (.literal (.pid 0))
  (.literal hello), .receive "$receive" (.equals (.literal hello)), .returnValue (.literal hello)] [] []
private def final : LocalState := .stopped [("$receive", hello), ("$send", hello), ("$self", .pid 0)] [] [] hello

/-- Both receive and signal handling are retained, in order, by the generated
rule program when both are enabled. -/
example : (Lynx.Shen.RootStepSpec.run Lynx.Shen.SingleRootReplayGenerated.rootRules
    (.live [] [.receive "received" (.equals (.literal hello)), .returnValue (.literal hello)] [later] [hello])).length = 2 := by decide

/-- Reordering handle ahead of receive changes a competing schedule; the
canonical-order equality proof would reject this mutation. -/
example : ((Lynx.Shen.RootStepSpec.run [.handle, .receive]
    (.live [] [.receive "received" (.equals (.literal hello)), .returnValue (.literal hello)] [later] [hello])).map Prod.fst).head? =
    some (.handle 0 0 later) := by decide

/-- Omitting the queue append or changing the destination breaks the send
transformation checked against the source rule. -/
example : Lynx.Shen.SendRuleSpec.execute ⟨0, 0, .bindMessage .input, .input⟩
    [] "sent" "hello" [] [] [] ≠
      (Event.send 0 0 hello, .live [("sent", hello)] [] [hello] []) := by
  simp [Lynx.Shen.SendRuleSpec.execute, Lynx.Shen.SendRuleSpec.evalEnvironment,
    Lynx.Shen.SendRuleSpec.evalQueue, hello]
example : Lynx.Shen.SendRuleSpec.execute ⟨0, 1, .bindMessage .input, .appendMessage .input⟩
    [] "sent" "hello" [] [] [] ≠
      (Event.send 0 0 hello, .live [("sent", hello)] [] [hello] []) := by
  simp [Lynx.Shen.SendRuleSpec.execute, Lynx.Shen.SendRuleSpec.evalEnvironment,
    Lynx.Shen.SendRuleSpec.evalQueue, hello]

/-- A drop-on-skip mutation loses the earlier unmatched message. -/
example : Lynx.Shen.ReceiveRuleSpec.select .drop "hello" [later, hello] = some (hello, []) := by decide
example : Lynx.Shen.ReceiveRuleSpec.select .keep "hello" [later, hello] = some (hello, [later]) := by decide

/-- Omitting the selected binding or returning the original mailbox changes
the generated receive state. -/
example : Lynx.Shen.ReceiveRuleSpec.evalEnvironment "received" hello [] .input ≠ [("received", hello)] := by simp [Lynx.Shen.ReceiveRuleSpec.evalEnvironment]
example : Lynx.Shen.ReceiveRuleSpec.evalMailbox [later, hello] [later] .original ≠ [later] := by decide

/-- An unmatched receive waits rather than producing a transition. -/
example : Lynx.Shen.ReceiveRuleSpec.execute Lynx.Shen.SingleRootReplayGenerated.receivePlan [] "received" "hello"
    [.returnValue (.literal hello)] [] [later] = [] := by rfl

/-- Queue-retention and mailbox-omission mutations change FIFO delivery. -/
example : Lynx.Shen.HandleRuleSpec.evalQueue [hello] [] .original ≠ [] := by
  simp [Lynx.Shen.HandleRuleSpec.evalQueue]
example : Lynx.Shen.HandleRuleSpec.evalMailbox hello [later] .input ≠ [later, hello] := by
  simp [Lynx.Shen.HandleRuleSpec.evalMailbox]

/-- An empty queue waits; a nonempty queue removes exactly its head and
appends it behind the existing mailbox. -/
example : Lynx.Shen.HandleRuleSpec.execute Lynx.Shen.SingleRootReplayGenerated.handlePlan [] [] [] [later] = [] := by rfl
example : Lynx.Shen.HandleRuleSpec.execute Lynx.Shen.SingleRootReplayGenerated.handlePlan [] [] [hello, later] [later] =
    [(.handle 0 0 hello, .live [] [] [later] [later, hello])] := by rfl

/-- The same portable witness replays through the generated root interpreter. -/
private theorem replayed : Lynx.Shen.GeneratedRootReplay.replay 5 initial LynxTest.SelfRoundtripReplay.trace = some final := by rfl

theorem fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact Lynx.Shen.GeneratedRootReplay.replay_reaches "hello" "hello" "hello" 5 LynxTest.SelfRoundtripReplay.trace _ _ _ hello replayed

end LynxTest.ShenGeneratedRootReplay

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SendRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReceiveRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.HandleRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.RootStepSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedRootReplay
  LynxTest.ProofAudit.checkModule `LynxTest.ShenGeneratedRootReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReceiveRuleSpec.select_keep_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_handle_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_handle_wait
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_receive_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_receive_wait
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_send_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.canonical_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedRootReplay.generated_steps_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedRootReplay.replay_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedRootReplay.replay_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenGeneratedRootReplay.fixture_reaches
