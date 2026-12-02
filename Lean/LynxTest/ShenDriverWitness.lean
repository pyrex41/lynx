module

public meta import LynxTest.ProofAudit
import Lynx.Shen.GeneratedDriverWitness

namespace LynxTest.ShenDriverWitness

open Lynx.Shen.GeneratedShenSyntax
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

private def program : List Instruction := [.self "x", .returnValue (.literal (.atom "ok"))]
private def rest : List Instruction := [.returnValue (.literal (.atom "ok"))]
private def initial : LocalState := .live [] program [] []
private def middle : LocalState := .live [("x", .pid 0)] rest [] []
private def final : LocalState := .stopped [("x", .pid 0)] [] [] (.atom "ok")
private def steps (env : Env) (code : List Instruction) : List SValue :=
  (encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code [] []))).getD []

private def external : String → List SValue → Option SValue
  | "crg.decision", .symbol "true" :: _ => some (.symbol "terminal")
  | "crg.decision", .symbol "false" :: _ => some (.symbol "continue-step")
  | "cr.step", [.symbol "self-step"] => some (.list [.symbol "found", .integer 0, portableEventEncoding .self])
  | "cr.step", [.symbol "exit-step"] => some (.list [.symbol "found", .integer 0, portableEventEncoding (.exit "ok")])
  | "crg.steps", [state] => runDispatchSource (modeledCall 28) state
  | "crg.pick", [.integer 0, .list (value :: _)] => some (.list [.symbol "found", value])
  | "crg.decrement", [.integer 2] => some (.integer 1)
  | "crg.decrement", [.integer 1] => some (.integer 0)
  | "crg.atom-goal", [.string "ok", .string "ok"] => some (.symbol "true")
  | _, _ => none

private theorem exactDispatch (env : Env) (code : List Instruction) (valid : LiteralCode code) :
    runDispatchSource (modeledCall 28) (liveEncoding env code [] []) = some (.list (steps env code)) := by
  have h := composed_steps env code valid [] []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
  rw [← h]
  obtain ⟨values, hv⟩ := encoded_steps_exists env code valid [] []
  simp [steps, hv]

private theorem tailWitness : DriverWitness external "ok" 1 middle [.symbol "exit-step"]
    [⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode rest := .returnValue "ok"
  refine DriverWitness.step 0 [("x", .pid 0)] rest [] [] valid (.symbol "exit-step") [] [] 0
    (.exit "ok") (.exit "ok") final final (steps [("x", .pid 0)] rest) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · exact exactDispatch _ _ valid
  · exact exactDispatch _ _ valid
  · rfl
  · rfl
  · exact DriverWitness.done 0 [("x", .pid 0)] [] [] rfl rfl

private theorem witness : DriverWitness external "ok" 2 initial [.symbol "self-step", .symbol "exit-step"]
    [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] final := by
  have valid : LiteralCode program := .self _ _ (.returnValue _)
  refine DriverWitness.step 1 [] program [] [] valid (.symbol "self-step") [.symbol "exit-step"]
    [⟨0, .exit 0 (.atom "ok")⟩] 0 .self .self middle final (steps [] program) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · exact exactDispatch _ _ valid
  · exact exactDispatch _ _ valid
  · rfl
  · rfl
  · exact tailWitness

/-- A two-step source-linked driver witness and typed replay both succeed. -/
example : runDriverSource external 44 "cr.replay"
    [.list [.symbol "self-step", .symbol "exit-step"], stateEncoding initial, .string "ok", .integer 2] =
      some (.list [.symbol "witness"]) := by
  exact witness.driver
example : sourceReplay 2 initial [⟨0, .self 0⟩, ⟨0, .exit 0 (.atom "ok")⟩] = some final := by
  exact witness.sourceReplay

end LynxTest.ShenDriverWitness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenDriverWitness
