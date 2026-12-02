module

public meta import LynxTest.ProofAudit
import Lynx.Shen.GeneratedObjectWitness

namespace LynxTest.ShenObjectWitness

open Lynx.Shen.GeneratedShenSyntax
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec

private def program : List Instruction := [.self "x", .returnValue (.literal (.atom "ok"))]
private def rest : List Instruction := [.returnValue (.literal (.atom "ok"))]
private def initial : LocalState := .live [] program [] []
private def middle : LocalState := .live [("x", .pid 0)] rest [] []
private def final : LocalState := .stopped [("x", .pid 0)] [] [] (.atom "ok")

/-- The fixture supplies only the remaining dispatcher callback contract. -/
private def external : String → List SValue → Option SValue
  | "crg.steps", [state] => runDispatchSource (modeledCall 28) state
  | _, _ => none

private theorem tailWitness : ObjectWitness external "ok" 1 middle [canonicalStepObject 0 (.exit "ok")]
    [⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode rest := .returnValue "ok"
  refine ObjectWitness.step 0 [("x", .pid 0)] rest [] [] valid [] [] 0
    (.exit "ok") (.exit "ok") final final ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · exact ObjectWitness.done 0 [("x", .pid 0)] [] []

private theorem witness : ObjectWitness external "ok" 2 initial
    [canonicalStepObject 0 .self, canonicalStepObject 0 (.exit "ok")]
    [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode program := .self _ _ (.returnValue _)
  refine ObjectWitness.step 1 [] program [] [] valid [canonicalStepObject 0 (.exit "ok")]
    [⟨0, .exit 0 (.atom "ok")⟩] 0 .self .self middle final ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · exact tailWitness

/-- No field, step or helper callbacks are assumed by the two-step fixture. -/
example : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields external))) 44 "cr.replay"
    [.list [canonicalStepObject 0 .self, canonicalStepObject 0 (.exit "ok")],
      stateEncoding initial, .string "ok", .integer 2] =
      some (.list [.symbol "witness"]) := witness.driver
example : sourceReplay 2 initial [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] = some final := witness.sourceReplay

end LynxTest.ShenObjectWitness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenObjectWitness
