import LynxTest.ShenTimerRange

/-! Active relative-timer cancellation, at the reply boundary only.

For a duration `d` and nonnegative elapsed milliseconds `e`, the arithmetic
model of OTP's clamped reply is `d - e` in naturals. Lynx instead subtracts
in integers. Choosing `min e d` as Lynx's abstract elapsed reproduces the
clamped reply, including zero when `e ≥ d`. This is a local inclusion of
reply values, not a simulation of clocks, scheduler runs, or post-states.
OTP 28.1.1 `erts/emulator/beam/erl_hl_timer.c`, `access_btm` and
`get_time_left`, cancel an active timer then compare its timeout tick with
the rounded-up current tick, returning zero when overdue; `return_info`
maps a negative sentinel to `false`. The natural subtraction here assumes
the relative deadline tick is the start tick plus `d` and `e` is the
nonnegative difference to that rounded current tick. It is not a claim that
unrounded wall-clock elapsed milliseconds satisfy that equation.
In particular, elapsed choices at several cancellations may be correlated in
OTP, and `false` requires a separate expired/absent-timer argument.

The signed Lynx domain is exactly the integers at most `d`, not just
`[0,d]`. Thus the reverse inclusion fails. This audit does not authorize
general timer rules: absolute deadlines use a monotonic clock origin (which can
be negative), are not relative durations, and `send_after/4` with `abs = true`
is exhausted in Lynx. Real-clock rounding, limits, races and reachability also
need independent justification before applying this arithmetic to OTP runs.
-/

namespace LynxTest.ShenTimerDomain

open Lynx Lynx.Concurrent

attribute [local instance high] Kernel.pidBEq

/-- All and only signed integers no greater than the duration can be returned
by an active cancellation as the abstract elapsed input varies. -/
theorem signed_domain (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer)
    (reply : Int) :
    (∃ elapsed : Nat, ∃ after,
      ({ state with elapsed := fun _ _ => elapsed }).request pid next (.cancelTimer reference) =
        .reply (.integer reply) after) ↔ reply ≤ (timer.duration : Int) := by
  constructor
  · rintro ⟨elapsed, after, result⟩
    rw [ShenTimerRange.active_request { state with elapsed := fun _ _ => elapsed }
      pid next reference timer found] at result
    have eq : (timer.duration : Int) - elapsed = reply := by
      injection result with eq
      exact Term.integer.inj eq
    omega
  · intro bound
    let elapsed := Int.toNat ((timer.duration : Int) - reply)
    refine ⟨elapsed, ?_⟩
    rw [ShenTimerRange.active_request { state with elapsed := fun _ _ => elapsed }
      pid next reference timer found]
    refine ⟨({ state with
      elapsed := fun _ _ => elapsed
      timers := Kernel.filter (·.reference != reference) state.timers
      timerCanceled := true }.modify pid fun process =>
        { process with cancels := process.cancels + 1 }), ?_⟩
    congr 2
    dsimp [elapsed]
    omega

/-- Every clamped active reply is an actual Lynx request reply, with an
explicit bounded elapsed witness. -/
theorem clamped_reply_simulated (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer)
    (elapsed : Nat) :
    ∃ after, ({ state with elapsed := fun _ _ => min elapsed timer.duration }).request
      pid next (.cancelTimer reference) =
        .reply (.integer (timer.duration - elapsed : Nat)) after := by
  rw [ShenTimerRange.active_request
    { state with elapsed := fun _ _ => min elapsed timer.duration } pid next reference timer found]
  refine ⟨({ state with
    elapsed := fun _ _ => min elapsed timer.duration
    timers := Kernel.filter (·.reference != reference) state.timers
    timerCanceled := true }.modify pid fun process =>
      { process with cancels := process.cancels + 1 }), ?_⟩
  congr 2
  simp only
  omega

/-- A universal property of all Lynx active replies also holds of every
clamped reply. This is the direction needed to avoid false acceptance at this
single reply boundary, conditional on the arithmetic and active-timer premise. -/
theorem universal_reply_transfer (state : State) (pid : PID) (next : Term → Result α)
    (reference : _) (timer : Timer)
    (found : Kernel.find? (·.reference == reference) state.timers = some timer)
    (property : Term → Prop)
    (allModel : ∀ elapsed after reply,
      ({ state with elapsed := fun _ _ => elapsed }).request pid next (.cancelTimer reference) =
        .reply reply after → property reply)
    (elapsed : Nat) : property (.integer (timer.duration - elapsed : Nat)) := by
  obtain ⟨after, result⟩ := clamped_reply_simulated state pid next reference timer found elapsed
  exact allModel _ after _ result

end LynxTest.ShenTimerDomain

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenTimerDomain
