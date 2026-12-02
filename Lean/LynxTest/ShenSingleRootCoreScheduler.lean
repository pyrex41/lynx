import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import Lynx.Shen.SingleRootCoreScheduler

namespace LynxTest.ShenSingleRootCoreScheduler

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootCoreScheduler

private def message : Value := .atom "hello"
private def code : List Instruction :=
  [.receive "$receive" (.equals (.literal message)), .returnValue (.literal message)]
private def env : Env := [("$send", message), ("$self", .pid 0)]

/-- The generated Result enters the receive phase after reading the actual
root PID and sending the original message. -/
theorem generated_shape (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Erlang.lynx_self_roundtrip.«run/0» dispatch =
      .get (fun environment => .send environment.currentPid (.atom "hello") (sourceReceive "hello" "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  rfl

/-- The captured translated function reaches the related receive state from
fresh startup, with the extra scheduler stutter shown in the trace. -/
theorem generated_prefix (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Run (.start {} (Erlang.lynx_self_roundtrip.«run/0» dispatch) (fun _ _ => 0))
      [.internal [], .internal [], .send [] [] (.atom "hello"),
        .handle [] ⟨[], .message (.atom "hello")⟩]
      (.running (state [] [message]) [([], Task.root (sourceReceive "hello" "hello"))] none false) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact translated_receive_prefix "hello" "hello" "hello"

/-- The actual generated receive and its reference instruction both select
the message and continue in the same compiled root state. -/
theorem concrete_receive :
    let next := LocalState.live (("$receive", message) :: env) [.returnValue (.literal message)] [] []
    Lynx.Shen.ConcurrentReference.Branch.step (.receive 0 message) (reference next) ∈
      choices (reference (.live env code [] [message])) ∧
    Step (.running (state [] [message]) [([], Task.root (sourceReceive "hello" "hello"))] none false)
      (.receive [] (.atom "hello")) (runtime next) := by
  apply receive_correspondence env "hello" "hello" [] [message] message []
  simp [select, message, value_beq_self]

/-- Every actual finite receive-phase run, including signal-delivery choices,
is reflected with its exact reference trace. -/
example {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    (run : Run (.running (state [] [message]) [([], Task.root (sourceReceive "hello" "hello"))] none false)
      events last) :
    ∃ actions final, events = actions.map event ∧
      FragmentRun (.live env code [] [message]) actions final ∧ Phase final last := by
  have safe : Lynx.Shen.SingleRootSafety.SafeState (.live env code [] [message]) := by
    apply Lynx.Shen.SingleRootSafety.Safe.receive
    intro selected
    exact Lynx.Shen.SingleRootSafety.Safe.returnValue _ _ _ rfl
  obtain ⟨actions, final, traceEq, reflected, phase, _⟩ :=
    phase_run_reverse run (.live env code [] [message]) (.receiving ..) safe
  exact ⟨actions, final, traceEq, reflected, phase⟩

end LynxTest.ShenSingleRootCoreScheduler

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootCoreScheduler
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootCoreScheduler
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCoreScheduler.receive_correspondence
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCoreScheduler.receive_step_reverse
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCoreScheduler.phase_run_forward
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCoreScheduler.phase_run_reverse
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCoreScheduler.translated_receive_prefix
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootCoreScheduler.generated_prefix
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootCoreScheduler.generated_shape
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootCoreScheduler.concrete_receive
