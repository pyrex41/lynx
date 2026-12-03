import Lynx.Concurrent
import LynxTest.ProofAudit

/-! Concrete lifetime checks against the runtime transitions. The reference
is allocated by process `[1]`, but the timer's destination is process `[2]`.
Firing queues a signal; it does not immediately deliver it to the mailbox. -/

namespace LynxTest.ShenTimerLifetime

open Lynx Lynx.Concurrent

def timer : Timer :=
  { reference := [1, 1], destination := [2], message := .atom "tick", duration := 10 }

def initial : State :=
  { processes := [([1], {}), ([2], {})], timers := [timer] }

def afterDestinationDeath : State := initial.terminate [2] (.atom "normal")
def afterOwnerDeath : State := initial.terminate [1] (.atom "normal")
def afterExpiry : State := initial.fire timer

/-- Destination death removes the timer even while its allocating process lives. -/
theorem destination_death :
    afterDestinationDeath.timers = [] ∧
    afterDestinationDeath.alive [1] = true ∧
    afterDestinationDeath.alive [2] = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Killing the owner instead does not remove a timer addressed elsewhere. -/
theorem owner_death :
    afterOwnerDeath.timers = [timer] ∧
    afterOwnerDeath.alive [1] = false ∧
    afterOwnerDeath.alive [2] = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem cancel_after_destination_death :
    afterDestinationDeath.request [1] (fun _ => (Result.ok (Term.atom "ok")))
      (.cancelTimer [1, 1]) = .reply (.atom "false") afterDestinationDeath := by
  rfl

/-- Expiry wins before delivery: the signal is queued but the mailbox is empty,
and cancellation already returns false. -/
theorem expiry_before_delivery :
    afterExpiry.timers = [] ∧
    (afterExpiry.process [2]).queue = [{ source := clock, signal := .message (.atom "tick") }] ∧
    (afterExpiry.process [2]).mailbox = [] ∧
    afterExpiry.request [1] (fun _ => (Result.ok (Term.atom "ok")))
      (.cancelTimer [1, 1]) = .reply (.atom "false") afterExpiry := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end LynxTest.ShenTimerLifetime

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenTimerLifetime
