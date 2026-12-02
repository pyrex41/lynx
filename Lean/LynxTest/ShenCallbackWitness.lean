module

public meta import LynxTest.ProofAudit
import Lynx.Shen.GeneratedCallbackWitness

namespace LynxTest.ShenCallbackWitness

open Lynx.Shen.GeneratedShenSyntax
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

private def program : List Instruction := [.self "x", .returnValue (.literal (.atom "ok"))]
private def rest : List Instruction := [.returnValue (.literal (.atom "ok"))]
private def initial : LocalState := .live [] program [] []
private def middle : LocalState := .live [("x", .pid 0)] rest [] []
private def final : LocalState := .stopped [("x", .pid 0)] [] [] (.atom "ok")

/-- This fixture supplies only step decoding and a dispatcher delegation. -/
private def external : String → List SValue → Option SValue
  | "cr.step", [.symbol "self-step"] => some (.list [.symbol "found", .integer 0, portableEventEncoding .self])
  | "cr.step", [.symbol "exit-step"] => some (.list [.symbol "found", .integer 0, portableEventEncoding (.exit "ok")])
  | "crg.steps", [state] => runDispatchSource (modeledCall 28) state
  | _, _ => none

private theorem tailWitness : DecodedWitness external "ok" 1 middle [.symbol "exit-step"]
    [⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode rest := .returnValue "ok"
  refine DecodedWitness.step 0 [("x", .pid 0)] rest [] [] valid (.symbol "exit-step") [] [] 0
    (.exit "ok") (.exit "ok") final final ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · exact DecodedWitness.done 0 [("x", .pid 0)] [] []

private theorem witness : DecodedWitness external "ok" 2 initial [.symbol "self-step", .symbol "exit-step"]
    [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode program := .self _ _ (.returnValue _)
  refine DecodedWitness.step 1 [] program [] [] valid (.symbol "self-step") [.symbol "exit-step"]
    [⟨0, .exit 0 (.atom "ok")⟩] 0 .self .self middle final ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · exact tailWitness

/-- Both helper-composed driver execution and typed replay accept the witness. -/
example : runDriverSource (sourceCallbacks external) 44 "cr.replay"
    [.list [.symbol "self-step", .symbol "exit-step"], stateEncoding initial, .string "ok", .integer 2] =
      some (.list [.symbol "witness"]) := witness.driver
example : sourceReplay 2 initial [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] = some final := witness.sourceReplay

end LynxTest.ShenCallbackWitness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenCallbackWitness
