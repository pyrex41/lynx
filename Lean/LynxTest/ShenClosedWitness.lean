module

public meta import LynxTest.ProofAudit
public import Lynx.Shen.GeneratedInvalidDriver
public import LynxTest.Fixtures.SelfRoundtripReplay

namespace LynxTest.ShenClosedWitness

open Lynx.Shen.GeneratedShenSyntax
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec

private def hello : Value := .atom "hello"
private def ret : List Instruction := [.returnValue (.literal hello)]
private def receiveCode : List Instruction := .receive "$receive" (.equals (.literal hello)) :: ret
private def sendCode : List Instruction := .send "$send" (.literal (.pid 0)) (.literal hello) :: receiveCode
private def fullCode : List Instruction := .self "$self" :: sendCode
private def env1 : Env := [("$self", .pid 0)]
private def env2 : Env := ("$send", hello) :: env1
private def env3 : Env := ("$receive", hello) :: env2
private def s0 : LocalState := .live [] fullCode [] []
private def s1 : LocalState := .live env1 sendCode [] []
private def s2 : LocalState := .live env2 receiveCode [hello] []
private def s3 : LocalState := .live env2 receiveCode [] [hello]
private def s4 : LocalState := .live env3 ret [] []
private def final : LocalState := .stopped env3 [] [] hello

private def exitNode := canonicalStepObject 0 (.exit "hello")
private def receiveNode := canonicalStepObject 0 (.receive "hello")
private def handleNode := canonicalStepObject 0 (.handle "hello")
private def sendNode := canonicalStepObject 0 (.send "hello")
private def selfNode := canonicalStepObject 0 .self
private def nodes : List SValue := [selfNode, sendNode, handleNode, receiveNode, exitNode]

private theorem w4 : ClosedObjectWitness "hello" 1 s4 [exitNode] [⟨0, .exit 0 hello⟩] final := by
  have valid : LiteralCode ret := .returnValue "hello"
  refine ClosedObjectWitness.step 0 env3 ret [] [] valid [] [] 0 (.exit "hello") (.exit "hello") final final ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · exact ClosedObjectWitness.done 0 env3 [] []

private theorem w3 : ClosedObjectWitness "hello" 2 s3 [receiveNode, exitNode]
    [⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] final := by
  have valid : LiteralCode receiveCode := .receive _ _ _ (.returnValue _)
  refine ClosedObjectWitness.step 1 env2 receiveCode [] [hello] valid [exitNode] [⟨0, .exit 0 hello⟩] 0
    (.receive "hello") (.receive "hello") s4 final ?_ ?_ ?_ ?_
  · decide
  · rfl
  · simp [Lynx.Shen.RootStepSpec.run, Lynx.Shen.SingleRootReplayGenerated.rootRules,
      Lynx.Shen.RootStepSpec.applyRule, Lynx.Shen.ReceiveRuleSpec.execute,
      Lynx.Shen.SingleRootReplayGenerated.receivePlan, Lynx.Shen.ReceiveRuleSpec.select,
      Lynx.Shen.ReceiveRuleSpec.evalEnvironment, Lynx.Shen.ReceiveRuleSpec.evalMailbox,
      receiveCode, ret, hello, s4, env2, env3, env1, portableEventMeaning]
  · exact w4

private theorem w2 : ClosedObjectWitness "hello" 3 s2 [handleNode, receiveNode, exitNode]
    [⟨0, .handle 0 0 hello⟩, ⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] final := by
  have valid : LiteralCode receiveCode := .receive _ _ _ (.returnValue _)
  refine ClosedObjectWitness.step 2 env2 receiveCode [hello] [] valid [receiveNode, exitNode]
    [⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] 0 (.handle "hello") (.handle "hello") s3 final ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · exact w3

private theorem w1 : ClosedObjectWitness "hello" 4 s1 [sendNode, handleNode, receiveNode, exitNode]
    [⟨0, .send 0 0 hello⟩, ⟨0, .handle 0 0 hello⟩, ⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] final := by
  have valid : LiteralCode sendCode := .send _ _ _ (.receive _ _ _ (.returnValue _))
  refine ClosedObjectWitness.step 3 env1 sendCode [] [] valid [handleNode, receiveNode, exitNode]
    [⟨0, .handle 0 0 hello⟩, ⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] 0 (.send "hello") (.send "hello") s2 final ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · exact w2

private theorem witness : ClosedObjectWitness "hello" 5 s0 nodes LynxTest.SelfRoundtripReplay.trace final := by
  have valid : LiteralCode fullCode := .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  refine ClosedObjectWitness.step 4 [] fullCode [] [] valid [sendNode, handleNode, receiveNode, exitNode]
    [⟨0, .send 0 0 hello⟩, ⟨0, .handle 0 0 hello⟩, ⟨0, .receive 0 hello⟩, ⟨0, .exit 0 hello⟩] 0
    .self .self s1 final ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · exact w1

/-- The actual fixture trace reaches a driver witness in the source model,
without external callback assumptions. -/
private theorem closed_driver : runDriverSource
    (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch (fun _ _ => none)))))
    80 "cr.replay" [.list nodes, stateEncoding s0, .string "hello", .integer 5] =
      some (.list [.symbol "witness"]) := by
  exact witness.driver (fun _ _ => none)

/-- Reflection requires only the selected source output, not a typed choice. -/
private theorem reflected_self (values : List SValue) (next : SValue)
    (dispatch : runDispatchSource (modeledCall 28) (liveEncoding [] fullCode [] []) = some (.list values))
    (selected : values[0]? = some (.list [.symbol "transition", portableEventEncoding .self, next])) :
    stateEncoding s1 = next := by
  have valid : LiteralCode fullCode := .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  obtain ⟨state, chosen, encoded⟩ := dispatch_portable_reflects [] fullCode valid [] [] 0 values .self next dispatch selected
  have same : state = s1 := by
    change some (Event.self 0, s1) = some (Event.self 0, state) at chosen
    simpa using chosen.symm
  simpa [same] using encoded

private def portableTrace : List (Fin 2 × PortableEvent) :=
  [(0, .self), (0, .send "hello"), (0, .handle "hello"), (0, .receive "hello"), (0, .exit "hello")]

/-- The same real fixture reaches its goal via the reverse driver theorem. -/
private theorem reverse_fixture_reaches :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated "hello" "hello" "hello") (.ok (.atom "hello")) := by
  apply canonical_driver_reaches (fun _ _ => none) "hello" "hello" "hello" portableTrace 5
  simpa [portableTrace, canonicalTrace, nodes, selfNode, sendNode, handleNode, receiveNode, exitNode,
    s0, fullCode, sendCode, receiveCode, ret, hello] using closed_driver

/-- Reordered transport fields decode to the same portable event and index. -/
private theorem reordered_node_decodes : DecodedNodes (fun _ _ => none)
    [fieldObjectEncoding [("event", portableEventTransport (.send "hello")), ("index", portableIndexTransport 0)]] := by
  intro node member
  simp only [List.mem_singleton] at member
  subst node
  exact ⟨0, .send "hello", source_step_reversed (fun _ _ => none) 0 (.send "hello") (by decide)⟩

private theorem decoded_fixture_reaches :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated "hello" "hello" "hello") (.ok (.atom "hello")) := by
  have wellFormed : DecodedNodes (fun _ _ => none) nodes := by
    simpa [portableTrace, canonicalTrace, nodes, selfNode, sendNode, handleNode, receiveNode, exitNode] using
      canonical_trace_decoded (fun _ _ => none) portableTrace
  apply decoded_driver_reaches (fun _ _ => none) "hello" "hello" "hello" nodes wellFormed 5
  simpa [nodes, selfNode, sendNode, handleNode, receiveNode, exitNode,
    s0, fullCode, sendCode, receiveCode, ret, hello] using closed_driver

public theorem closed_fixture_reaches :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated "hello" "hello" "hello") (.ok (.atom "hello")) := by
  exact ClosedObjectWitness.reaches "hello" "hello" "hello" 5 nodes LynxTest.SelfRoundtripReplay.trace
    env3 [] [] hello witness

end LynxTest.ShenClosedWitness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenClosedWitness
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.closed_driver
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.reflected_self
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_zero_rejects
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_empty_live_rejects
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_empty_stopped_goal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_selected_missing
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_selected_mismatch
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_step_to_selection
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.portable_comparison_reflects
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.successful_step_reflects
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.canonical_driver_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.canonical_driver_replay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.canonical_driver_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.reverse_fixture_reaches
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decoded_driver_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decoded_driver_replay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.decoded_driver_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.reordered_node_decodes
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.decoded_fixture_reaches
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.index_source_inverts
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.event_source_inverts
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.index_source_classifies
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.event_source_classifies
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.source_driver_invalid_not_witness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.GeneratedShenSyntax.driver_blocked_decoder
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenClosedWitness.closed_fixture_reaches
