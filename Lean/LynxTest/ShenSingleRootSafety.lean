import LynxTest.ProofAudit
import Lynx.Shen.SingleRootSafety

namespace LynxTest.ShenSingleRootSafety

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSafety

private def message : Value := .atom "hello"
private def code : List Instruction :=
  [.send "sent" (.literal (.pid 0)) (.literal message),
   .receive "received" (.equals (.literal message)), .returnValue (.variable "received")]

private theorem safe : Safe [] code := by
  apply Safe.send
  apply Safe.receive
  intro selected
  exact Safe.returnValue _ _ selected (by rfl)

/-- Every actual terminal run of the sample is either blocked or returns a
represented value, including schedules that delay signal handling. -/
example {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (runtime (.live [] code [] [])) events last) (terminal : Terminal last outcome) :
    outcome = .deadlock ∨ ∃ value, outcome = .ok (term value) :=
  terminal_outcome (show SafeState (.live [] code [] []) from safe) run terminal

/-- An infinite receive with no messages is a genuine terminal deadlock. -/
example : Terminal (runtime (.live [] [.receive "x" (.equals (.literal message)),
    .returnValue (.variable "x")] [] [])) .deadlock := by
  apply Terminal.stuck
  apply (deadlock_iff_no_reference_step [] _ [] [] ?_).2
  · intro action target member
    simp [reference, Lynx.Shen.ConcurrentMachine.choices, Lynx.Shen.ConcurrentMachine.own,
      Lynx.Shen.ConcurrentMachine.handle, machine, process, Lynx.Shen.ConcurrentMachine.value, Lynx.Shen.ConcurrentMachine.select] at member
  · apply Safe.receive
    intro selected
    exact Safe.returnValue _ _ selected (by rfl)

end LynxTest.ShenSingleRootSafety

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootSafety
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootSafety
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.step_reverse
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.run_reverse
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.start_send_successors
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.deadlock_iff_no_reference_step
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.terminal_outcome
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.universal_return
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSafety.fragment_terminates
