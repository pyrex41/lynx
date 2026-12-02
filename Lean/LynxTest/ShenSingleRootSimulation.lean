import LynxTest.ProofAudit
import Lynx.Shen.SingleRootSimulation

namespace LynxTest.ShenSingleRootSimulation

open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Concurrent

private def message : Value := .atom "hello"
private def instructions : List Instruction :=
  [.send "sent" (.literal (.pid 0)) (.literal message),
   .receive "received" (.equals (.literal message)), .returnValue (.variable "received")]
private def finalEnv : Env := [("received", message), ("sent", message)]
private def actions : List Lynx.Shen.ConcurrentMachine.Event :=
  [.send 0 0 message, .handle 0 0 message, .receive 0 message, .exit 0 message]

private theorem sampleRun : FragmentRun (.live [] instructions [] []) actions (.stopped finalEnv [] [] message) := by
  unfold instructions actions finalEnv
  apply FragmentRun.step (.send ..)
  apply FragmentRun.step (.handle ..)
  apply FragmentRun.step (FragmentStep.receive [("sent", message)] "received"
    [.returnValue (.variable "received")] [] [message] message message [] (by rfl))
  apply FragmentRun.step (FragmentStep.returnValue
    [("received", message), ("sent", message)] [] [] (.variable "received") message (by rfl))
  exact .refl _

private theorem sampleSupported : Supported instructions := by
  exact .send _ _ _ (.receive _ _ _ (.returnValue _))

/-- The closed reference program composes to an actual terminal runtime run. -/
theorem sample_actual_terminal :
    let next := compile [.receive "received" (.equals (.literal message)),
      .returnValue (.variable "received")] [("sent", message)]
    Run (.start {} (.send [] (term message) next) (fun _ _ => 0))
      (.internal [] :: actions.map event) (runtime (.stopped finalEnv [] [] message)) ∧
      Terminal (runtime (.stopped finalEnv [] [] message)) (.ok (term message)) := by
  have result := closed_send_run "sent" message
    [.receive "received" (.equals (.literal message)), .returnValue (.variable "received")]
    finalEnv [] [] message actions sampleRun
  exact ⟨result.2.1, result.2.2.2⟩

/-- The independently enumerated reference choices are covered by the same
forward simulation, not only runs built directly from fragment constructors. -/
theorem sample_oracle_run :
    ReferenceRun (reference (.live [] instructions [] [])) actions (reference (.stopped finalEnv [] [] message)) :=
  (run_forward sampleRun).1

example := closed_oracle_send_terminal "sent" message
  [.receive "received" (.equals (.literal message)), .returnValue (.variable "received")]
  (.receive "received" message _ (.returnValue _))
  (reference (.stopped finalEnv [] [] message)) actions sample_oracle_run (by rfl)

example := oracle_terminal_forward sample_oracle_run (.live [] instructions [] []) rfl sampleSupported
  (by rfl)

example (last : Config) (trace : List Lynx.Shen.ConcurrentMachine.Event)
    (run : ReferenceRun
      (reference (.live [] (.self "me" :: instructions) [] [])) trace last)
    (finished : Lynx.Shen.ConcurrentMachine.finished last = true) :=
  closed_self_send_terminal "me" "sent" message
    [.receive "received" (.equals (.literal message)), .returnValue (.variable "received")]
    (.receive "received" message _ (.returnValue _)) last trace run finished

end LynxTest.ShenSingleRootSimulation

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootSimulation
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootSimulation
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.step_forward
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.oracle_step_complete
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.run_forward
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.oracle_run_complete
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.oracle_run_forward
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.returned_terminal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.oracle_terminal_forward
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.closed_send_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.closed_oracle_send_terminal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.start_send_terminal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSimulation.closed_self_send_terminal
