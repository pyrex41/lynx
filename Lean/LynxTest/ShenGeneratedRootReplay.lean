import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import LynxTest.Fixtures.SelfRoundtripReplay
import Lynx.Shen.GeneratedRootReplay
import Lynx.Shen.GeneratedShenTyped
import Lynx.Shen.GeneratedReceiveTyped
import Lynx.Shen.GeneratedComposed
import Lynx.Shen.GeneratedSourceReplay
import Lynx.Shen.GeneratedClosedWitness
import LynxTest.ShenClosedWitness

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

/-- Self PID and return-queue mutations violate the canonical source step. -/
example : Lynx.Shen.BasicRootRuleSpec.executeSelf ⟨0, 1, .bindPid .input⟩ [] "me" [] [] [] ≠
    (Event.self 0, .live [("me", .pid 0)] [] [] []) := by
  simp [Lynx.Shen.BasicRootRuleSpec.executeSelf, Lynx.Shen.BasicRootRuleSpec.selfEnvironment]
example : Lynx.Shen.BasicRootRuleSpec.executeReturn ⟨0, .input, .empty, .input, .input⟩ [] "hello" [later] [] ≠
    (Event.exit 0 hello, .stopped [] [later] [] hello) := by
  simp [Lynx.Shen.BasicRootRuleSpec.executeReturn, Lynx.Shen.BasicRootRuleSpec.returnValue,
    Lynx.Shen.BasicRootRuleSpec.returnEnvironment, Lynx.Shen.BasicRootRuleSpec.returnQueue,
    Lynx.Shen.BasicRootRuleSpec.returnMailbox, hello]

/-- Returning retains queued and handled messages in the diagnostic source
state while reporting the exact value. -/
example : Lynx.Shen.BasicRootRuleSpec.executeReturn Lynx.Shen.SingleRootReplayGenerated.returnPlan
    [] "hello" [later] [hello] = (Event.exit 0 hello, .stopped [] [later] [hello] hello) := by rfl

/-- The same portable witness replays through the generated root interpreter. -/
private theorem replayed : Lynx.Shen.GeneratedRootReplay.replay 5 initial LynxTest.SelfRoundtripReplay.trace = some final := by rfl

theorem fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact Lynx.Shen.GeneratedRootReplay.replay_reaches "hello" "hello" "hello" 5 LynxTest.SelfRoundtripReplay.trace _ _ _ hello replayed

private theorem initial_literal : LiteralState initial :=
  .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))

private theorem source_replayed : Lynx.Shen.GeneratedShenSyntax.sourceReplay 5 initial
    LynxTest.SelfRoundtripReplay.trace = some final := by
  rw [Lynx.Shen.GeneratedShenSyntax.sourceReplay_eq 5 initial initial_literal]
  exact replayed

/-- A mismatched claimed event cannot be replayed. -/
example : Lynx.Shen.GeneratedShenSyntax.sourceReplay 1 initial [⟨0, .exit 0 hello⟩] = none := by
  rw [Lynx.Shen.GeneratedShenSyntax.sourceReplay_eq 1 initial initial_literal]
  rfl

theorem source_fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact Lynx.Shen.GeneratedShenSyntax.sourceReplay_reaches "hello" "hello" "hello" 5
    LynxTest.SelfRoundtripReplay.trace _ _ _ hello source_replayed

/-- The source-linked closed witness transports to the real translated fixture. -/
theorem closed_source_fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact LynxTest.ShenClosedWitness.closed_fixture_reaches

/-- A running instruction and a queued signal remain two ordered choices. -/
private theorem source_dispatch_competing :
    ∃ values, Lynx.Shen.GeneratedShenSyntax.runDispatchSource
      (Lynx.Shen.GeneratedShenSyntax.modeledCall 28)
      (Lynx.Shen.GeneratedShenSyntax.liveEncoding []
        [.self "x", .returnValue (.literal (.atom "ok"))] [.atom "queued"] []) =
        some (.list values) ∧ values.length = 2 := by
  let valid : Lynx.Shen.RootStepSpec.LiteralCode
      [.self "x", .returnValue (.literal (.atom "ok"))] :=
    .self _ _ (.returnValue _)
  let values := (Lynx.Shen.GeneratedShenSyntax.encodeMany Lynx.Shen.GeneratedShenSyntax.codeEncoding
    (Lynx.Shen.RootStepSpec.run Lynx.Shen.SingleRootReplayGenerated.rootRules
      (.live [] [.self "x", .returnValue (.literal (.atom "ok"))] [.atom "queued"] []))).getD []
  refine ⟨values, ?_, ?_⟩
  · have h := Lynx.Shen.GeneratedShenSyntax.composed_steps [] _ valid [.atom "queued"] []
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
    rw [← h]
    rfl
  · rfl

/-- The source-linked driver rejects a nonempty trace at exhausted fuel. -/
example (external : String → List Lynx.Shen.GeneratedShenSyntax.SValue →
    Option Lynx.Shen.GeneratedShenSyntax.SValue) :
    Lynx.Shen.GeneratedShenSyntax.runDriverSource external 4 "cr.start-route"
      [.symbol "fuel", .list [.symbol "step"], .symbol "state", .symbol "goal", .integer 0] =
      some (.list [.symbol "rejected", .symbol "fuel"]) := by
  exact Lynx.Shen.GeneratedShenSyntax.source_fuel_rejected external 0 _ _ _ _ []

/-- The source-linked pick keeps index ordering and rejects unsupported indices. -/
example : Lynx.Shen.GeneratedShenSyntax.runPickSource 1 [.symbol "first", .symbol "second"] =
    some (.list [.symbol "found", .symbol "second"]) := by
  rw [Lynx.Shen.GeneratedShenSyntax.pick_source_exact]
  rfl
example : Lynx.Shen.GeneratedShenSyntax.runPickSource 2 [.symbol "first", .symbol "second"] =
    some (.symbol "missing") := by
  rw [Lynx.Shen.GeneratedShenSyntax.pick_source_exact]
  rfl

/-- The exact helper bodies clamp negative fuel and reject unequal goals. -/
example : Lynx.Shen.GeneratedShenSyntax.runDecrementSource (-1) = some (.integer 0) := by
  exact Lynx.Shen.GeneratedShenSyntax.decrement_source_nonpositive (-1) (by decide)
example : Lynx.Shen.GeneratedShenSyntax.runAtomGoalSource "ok" "wrong" = some (.symbol "false") := by
  rw [Lynx.Shen.GeneratedShenSyntax.atomGoal_source_typed]
  rfl

end LynxTest.ShenGeneratedRootReplay

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedClosedWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_dispatch_contract
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.ClosedObjectWitness.driver
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.ClosedObjectWitness.reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenGeneratedRootReplay.closed_source_fixture_reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldSyntax
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldSource
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldEval
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldProof
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldKeysProof
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.keysOk_exact
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.fields_source_exact
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedFieldCanonical
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedObjectWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.get_source_exact
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.fields_reject_duplicate
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.fields_reject_extra
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.fields_reject_nonstring
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.ObjectWitness.toTransportWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.ObjectWitness.driver
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.ObjectWitness.reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedStepSyntax
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedStepSource
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedStepEval
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedStepProof
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedTransportWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.event_source_decodes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.index_source_decodes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.step_source_rejects_fields
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.step_source_decodes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.TransportWitness.toDecodedWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.TransportWitness.driver
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.TransportWitness.reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedCallbackWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DecodedWitness.toDriverWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DecodedWitness.driver
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DecodedWitness.sourceReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DecodedWitness.reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedPrimitiveSource
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decrement_source_succ
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decrement_source_nonpositive
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.atomGoal_source_typed
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_decrement_contract
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_atomGoal_contract
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDecisionSource
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decision_source_exact
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_decision_continue
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_decision_terminal
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedPickSource
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.pick_source_exact
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_pick_discharges
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverContracts
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverWitness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_driver_step
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DriverWitness.driver
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DriverWitness.sourceReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.DriverWitness.reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.PortableEventEquality
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverEventProof
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.samePortableEvent_typed
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_selected_event_exact
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverSyntax
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverSource
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverEval
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDriverProof
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_fuel_rejected
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_terminal_wrong_goal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_event_mismatch
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_replay_route
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_continue_decrements
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedSourceReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.sourceReplay_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.sourceReplay_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenGeneratedRootReplay.source_fixture_reaches
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedDispatch
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedComposed
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.dispatch_correct
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.composed_steps
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenGeneratedRootReplay.source_dispatch_competing
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedReceiveSyntax
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedReceiveSource
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedReceiveProof
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedReceiveTyped
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.select_correct
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.receive_agrees_with_plan
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedShenSyntax
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedShenSource
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedShenTyped
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.handle_agrees_with_plan
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.handle_rejects_wrong_pid
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.send_agrees_with_plan
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.send_rejects_wrong_pid
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.self_agrees_with_plan
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.return_agrees_with_plan
  LynxTest.ProofAudit.checkModule `Lynx.Shen.BasicRootRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SendRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReceiveRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.HandleRuleSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.RootStepSpec
  LynxTest.ProofAudit.checkModule `Lynx.Shen.GeneratedRootReplay
  LynxTest.ProofAudit.checkModule `LynxTest.ShenGeneratedRootReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReceiveRuleSpec.select_keep_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_self_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.RootStepSpec.generated_return_eq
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
