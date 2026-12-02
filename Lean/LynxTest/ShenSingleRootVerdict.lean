import LynxTest.ProofAudit
import Lynx.Shen.SingleRootVerdict

namespace LynxTest.ShenSingleRootVerdict

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSafety
open Lynx.Shen.SingleRootVerdict

private def message : Value := .atom "hello"
private def code : List Instruction :=
  [.send "sent" (.literal (.pid 0)) (.literal message),
   .receive "received" (.equals (.literal message)), .returnValue (.variable "received")]
private def initial : LocalState := .live [] code [] []
private def goodResult (config : Lynx.Shen.ConcurrentMachine.Config) : Bool :=
  config.processes.all fun process => decide (process.status = .done message)
private theorem safe : SafeState initial := by
  apply Safe.send
  apply Safe.receive
  intro selected
  exact Safe.returnValue _ _ selected (by rfl)

/-- The budget covers all schedules; a smaller budget is rejected. -/
example : check 4 (reference initial) goodResult = true := by decide
example : check 3 (reference initial) goodResult = false := by decide
example : check 4 (reference initial) (fun _ => false) = false := by decide
example : check 2 (reference (.live [] [.returnValue (.variable "missing")] [] [])) (fun _ => true) = false := by decide
example : check 2 (reference (.live [] [.receive "x" (.equals (.literal message)),
    .returnValue (.variable "x")] [] [])) (fun _ => true) = false := by decide

private def final : LocalState :=
  .stopped [("received", message), ("sent", message)] [] [] message
private def actions : List Lynx.Shen.ConcurrentMachine.Event :=
  [.send 0 0 message, .handle 0 0 message, .receive 0 message, .exit 0 message]

/-- The existential theorem turns an enumerated terminal leaf into an actual run. -/
example : ∃ events env queue mailbox result,
    Run (runtime initial) events (runtime (.stopped env queue mailbox result)) ∧
    reference (.stopped env queue mailbox result) = reference final ∧
    Terminal (runtime (.stopped env queue mailbox result)) (.ok (term result)) := by
  apply existential (initial := initial) (Safe.supported safe)
  show Lynx.Shen.ConcurrentReference.Outcome.terminal (reference final) actions ∈
    explore oracle 4 (reference initial) []
  simp [Lynx.Shen.ConcurrentReference.explore, oracle, initial, code, reference, machine, process, choices, own, handle,
    value, select, value_beq_self, update, replace, enqueue, finished, final, actions, message]

/-- Kernel-reduced explorer output proves an actual Lynx terminal outcome for
all schedules of the closed root program. -/
theorem actual_universal {events : List Lynx.Concurrent.Event}
    {last : Lynx.Concurrent.Config Lynx.Term} {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (runtime initial) events last) (terminal : Terminal last outcome) :
    outcome = .ok (term message) := by
  obtain ⟨env, queue, mailbox, result, outcomeEq, good⟩ :=
    universal safe 4 goodResult (check_sound (by decide)) run terminal
  have eq : result = message := by
    simpa [goodResult, reference] using good
  simpa [eq] using outcomeEq

/-- The fresh `Config.start` takes exactly the scheduler stutter before the
same universal theorem applies. -/
theorem actual_fresh_universal {events : List Lynx.Concurrent.Event}
    {last : Lynx.Concurrent.Config Lynx.Term} {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (compile code []) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) : outcome = .ok (term message) := by
  cases run with
  | refl =>
    have none := terminal.successors_eq_nil
    change (Lynx.Concurrent.Config.start {} (compile code []) (fun _ _ => 0)).successors = [] at none
    rw [show code = .send "sent" (.literal (.pid 0)) (.literal message) ::
      [.receive "received" (.equals (.literal message)), .returnValue (.variable "received")] by rfl,
      start_send_successors] at none
    contradiction
  | step first rest =>
    change Step (.start {} (compile code []) (fun _ _ => 0)) _ _ at first
    rw [show code = .send "sent" (.literal (.pid 0)) (.literal message) ::
      [.receive "received" (.equals (.literal message)), .returnValue (.variable "received")] by rfl,
      Step, start_send_successors] at first
    simp only [List.mem_singleton, Prod.mk.injEq] at first
    obtain ⟨_, rfl⟩ := first
    exact actual_universal rest terminal

end LynxTest.ShenSingleRootVerdict

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootVerdict
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootVerdict
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootVerdict.check_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootVerdict.universal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootVerdict.existential
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootVerdict.actual_universal
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootVerdict.actual_fresh_universal
