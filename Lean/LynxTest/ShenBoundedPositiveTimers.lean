import LynxTest.ShenTimerDomain
import LynxTest.ShenTimerLifetime

/-! A finite, single relative timer experiment, not a production timer rule.

The duration is two abstract ticks. Cancellation nondeterministically chooses
elapsed 0, 1, or 2, representing the OTP-modeled clamped arithmetic discussed
in `ShenTimerDomain`; no wall-clock calibration or multi-timer clock consistency
is claimed. Fire removes the timer and queues a signal; handle consumes that
signal. Blocked actions are explicit and leave the state unchanged.
-/

namespace LynxTest.ShenBoundedPositiveTimers

open Lynx Lynx.Concurrent

inductive Phase where
  | active | canceled | queued | delivered
  deriving DecidableEq, Repr

inductive Action where
  | fire | cancel | handle
  deriving DecidableEq, Repr

inductive Observation where
  | blocked | fired | handled | remaining (n : Nat) | noTimer
  deriving DecidableEq, Repr

/-- The complete finite choice set for this one-timer abstraction. -/
def step : Phase → Action → List (Observation × Phase)
  | .active, .fire => [(.fired, .queued)]
  | .active, .cancel =>
      [(.remaining 2, .canceled), (.remaining 1, .canceled),
       (.remaining 0, .canceled)]
  | .queued, .handle => [(.handled, .delivered)]
  | .canceled, .cancel => [(.noTimer, .canceled)]
  | .queued, .cancel => [(.noTimer, .queued)]
  | .delivered, .cancel => [(.noTimer, .delivered)]
  | p, _ => [(.blocked, p)]

def timer : Timer :=
  { reference := [1, 1], destination := [2], message := .atom "tick", duration := 2 }

def initial : State :=
  { processes := [([1], {}), ([2], {})], timers := [timer] }

def fired : State := initial.fire timer

def entry : Entry := { source := clock, signal := .message (.atom "tick") }

/-- Handling first removes the queued entry, as the concurrent task does. -/
def popped : State :=
  fired.set [2] { fired.process [2] with queue := [] }

def delivered : State := (popped.handle [2] none entry).1

def next (_ : Term) : Result Term := .ok (.atom "ok")

def canceled : State :=
  ({ initial with elapsed := fun _ _ => 0, timers := [], timerCanceled := true }.modify
    [1] fun process => { process with cancels := process.cancels + 1 })

theorem cancel_runtime :
    ({ initial with elapsed := fun _ _ => 0 }).request [1] next (.cancelTimer [1, 1]) =
      .reply (.integer 2) canceled ∧
    canceled.request [1] next (.cancelTimer [1, 1]) =
      .reply (.atom "false") canceled := by
  exact ⟨rfl, rfl⟩

theorem fire_runtime :
    fired.timers = [] ∧ (fired.process [2]).queue = [entry] ∧
    (fired.process [2]).mailbox = [] := by
  exact ⟨rfl, rfl, rfl⟩

theorem handle_runtime :
    (delivered.process [2]).queue = [] ∧
    (delivered.process [2]).mailbox = [.atom "tick"] := by
  exact ⟨rfl, rfl⟩

/-- Every natural elapsed choice in the clamped arithmetic has a listed
transition, and is reproduced by an actual Lynx request. -/
theorem active_clamp_correspondence (elapsed : Nat) :
    ((.remaining (2 - elapsed), .canceled) ∈ step .active .cancel) ∧
    ∃ after, ({ initial with elapsed := fun _ _ => min elapsed 2 }).request
      [1] next (.cancelTimer [1, 1]) =
        .reply (.integer (2 - elapsed : Nat)) after := by
  constructor
  · simp [step]
    omega
  · exact ShenTimerDomain.clamped_reply_simulated initial [1] next [1, 1]
      timer rfl elapsed

/-- Conversely, every enumerated active-cancel reply is a clamped reply. -/
theorem active_choices_complete (n : Nat)
    (h : (.remaining n, .canceled) ∈ step .active .cancel) :
    ∃ elapsed : Nat, n = 2 - elapsed := by
  simp [step] at h
  rcases h with h | h | h <;> subst n
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem cancel_after_fire :
    fired.request [1] next (.cancelTimer [1, 1]) = .reply (.atom "false") fired := by
  rfl

theorem cancel_after_handle :
    delivered.request [1] next (.cancelTimer [1, 1]) =
      .reply (.atom "false") delivered := by
  rfl

/-- Exhaustive executable checks include zero, positive, false, and blocking. -/
theorem finite_audit :
    step .active .cancel =
      [(.remaining 2, .canceled), (.remaining 1, .canceled), (.remaining 0, .canceled)] ∧
    step .active .handle = [(.blocked, .active)] ∧
    step .queued .cancel = [(.noTimer, .queued)] ∧
    step .queued .handle = [(.handled, .delivered)] ∧
    step .delivered .fire = [(.blocked, .delivered)] ∧
    step .canceled .handle = [(.blocked, .canceled)] := by
  decide

/-- Each action has an outcome in each of the four finite phases. -/
theorem no_missing_action :
    ∀ p ∈ [Phase.active, .canceled, .queued, .delivered],
      ∀ a ∈ [Action.fire, .cancel, .handle], step p a ≠ [] := by
  decide

end LynxTest.ShenBoundedPositiveTimers

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenBoundedPositiveTimers
