import Lynx.Concurrent
import LynxTest.ProofAudit

/-! The elapsed input is an abstract model parameter, not a physical clock.
Each active cancellation consumes the current process's cancellation index.
Expired or otherwise absent timers instead return `false` without consuming it.
-/

namespace LynxTest.ShenTimerRange

open Lynx Lynx.Concurrent

attribute [local instance high] Kernel.pidBEq

theorem active_request (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer) :
    state.request pid next (.cancelTimer reference) =
      .reply (.integer (timer.duration - state.elapsed pid (state.process pid).cancels))
        ({ state with timers := Kernel.filter (·.reference != reference) state.timers
                      timerCanceled := true }.modify
          pid fun process => { process with cancels := process.cancels + 1 }) := by
  simp only [State.request]
  rw [found]

theorem absent_request (state : State) (pid : PID) (next : Term → Result α)
    (reference : _)
    (absent : Kernel.find? (·.reference == reference) state.timers = none) :
    state.request pid next (.cancelTimer reference) = .reply (.atom "false") state := by
  simp only [State.request]
  rw [absent]

/-- The nonnegative replies are precisely the inclusive range. -/
theorem active_range (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer)
    (remaining : Nat) :
    (∃ elapsed : Nat, ∃ after,
      ({ state with elapsed := fun _ _ => elapsed }).request pid next (.cancelTimer reference) =
        .reply (.integer remaining) after) ↔ remaining ≤ timer.duration := by
  constructor
  · rintro ⟨elapsed, after, reply⟩
    rw [active_request { state with elapsed := fun _ _ => elapsed } pid next reference timer found] at reply
    have eq : (timer.duration : Int) - elapsed = remaining := by
      injection reply with eq
      exact Term.integer.inj eq
    omega
  · intro bound
    refine ⟨timer.duration - remaining, ?_⟩
    rw [active_request { state with elapsed := fun _ _ => timer.duration - remaining } pid next reference timer found]
    refine ⟨({ state with
      elapsed := fun _ _ => timer.duration - remaining
      timers := Kernel.filter (·.reference != reference) state.timers
      timerCanceled := true }.modify
      pid fun process => { process with cancels := process.cancels + 1 }), ?_⟩
    congr 2
    simp only
    omega

/-- Unbounded model elapsed also permits a negative active-cancel reply. -/
theorem negative_reply (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer) :
    ∃ after, ({ state with elapsed := fun _ _ => timer.duration + 1 }).request
      pid next (.cancelTimer reference) = .reply (.integer (-1)) after := by
  rw [active_request { state with elapsed := fun _ _ => timer.duration + 1 } pid next reference timer found]
  refine ⟨({ state with
    elapsed := fun _ _ => timer.duration + 1
    timers := Kernel.filter (·.reference != reference) state.timers
    timerCanceled := true }.modify
    pid fun process => { process with cancels := process.cancels + 1 }), ?_⟩
  congr 2
  simp only
  omega

end LynxTest.ShenTimerRange

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenTimerRange
