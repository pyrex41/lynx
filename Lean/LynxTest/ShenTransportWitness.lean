module

public meta import LynxTest.ProofAudit
import Lynx.Shen.GeneratedTransportWitness

namespace LynxTest.ShenTransportWitness

open Lynx.Shen.GeneratedShenSyntax
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec

private def program : List Instruction := [.self "x", .returnValue (.literal (.atom "ok"))]
private def rest : List Instruction := [.returnValue (.literal (.atom "ok"))]
private def initial : LocalState := .live [] program [] []
private def middle : LocalState := .live [("x", .pid 0)] rest [] []
private def final : LocalState := .stopped [("x", .pid 0)] [] [] (.atom "ok")

private def node (event : PortableEvent) : SValue :=
  .list [.symbol "jo", .list [.list [.string "index", portableIndexTransport 0],
    .list [.string "event", portableEventTransport event]]]

/-- The fixture supplies object field operations and source-dispatch delegation;
it does not assert that JSON bytes or the Shen object helpers are refined. -/
private def external : String → List SValue → Option SValue
  | "sd.fields?", [.list [.symbol "jo", .list [.list [.string "index", _], .list [.string "event", _]]],
      .list [.string "index", .string "event"]] => some (.symbol "true")
  | "sd.get", [.list [.symbol "jo", .list [.list [.string "index", index], .list [.string "event", _]]],
      .string "index"] => some index
  | "sd.get", [.list [.symbol "jo", .list [.list [.string "index", _], .list [.string "event", event]]],
      .string "event"] => some event
  | "crg.steps", [state] => runDispatchSource (modeledCall 28) state
  | _, _ => none

private theorem tailWitness : TransportWitness external "ok" 1 middle [node (.exit "ok")]
    [⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode rest := .returnValue "ok"
  refine TransportWitness.step 0 [("x", .pid 0)] rest [] [] valid (node (.exit "ok")) [] [] 0
    (.exit "ok") (.exit "ok") final final ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact TransportWitness.done 0 [("x", .pid 0)] [] []

private theorem witness : TransportWitness external "ok" 2 initial [node .self, node (.exit "ok")]
    [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode program := .self _ _ (.returnValue _)
  refine TransportWitness.step 1 [] program [] [] valid (node .self) [node (.exit "ok")]
    [⟨0, .exit 0 (.atom "ok")⟩] 0 .self .self middle final ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact tailWitness

/-- The already-decoded two-step transport replays through all source models. -/
example : runDriverSource (sourceCallbacks (withSourceStep external)) 44 "cr.replay"
    [.list [node .self, node (.exit "ok")], stateEncoding initial, .string "ok", .integer 2] =
      some (.list [.symbol "witness"]) := witness.driver
example : sourceReplay 2 initial [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] = some final := witness.sourceReplay

end LynxTest.ShenTransportWitness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenTransportWitness
