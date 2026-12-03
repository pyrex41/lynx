import LynxTest.ShenZeroTimerRoundtrip

/-! Captured from the Lean runner's rendering of OTP 29 Core translation of
`zero_timer_roundtrip:run/0` (with `check_source` enabled). -/
namespace Erlang.zero_timer_roundtrip

set_option «match».ignoreUnusedAlts true in
def «run/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let vSelf ← Erlang.erlang.«self/0» lynxDispatch
  let _ ←
    Erlang.erlang.«send_after/3» lynxDispatch (Lynx.Term.integer 0) vSelf (Lynx.Term.atom "tick")
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
      Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
        (fun (_lynxReceiveEnv : Lynx.Environment) (_1 : Lynx.Term) =>
          (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Unit)
            match _1 with
            | Lynx.Term.atom "tick" => Option.some ()
            | _ => lynxReceiveNext () :
            Option Unit))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | () => pure (Lynx.Term.atom "true")
          | Option.none => pure (Lynx.Term.atom "true"))
    | _ => Lynx.Result.error Lynx.Exception.exhausted)

end Erlang.zero_timer_roundtrip

namespace LynxTest.ZeroTimerGenerated

open Lynx

theorem matches_normalized :
    Erlang.zero_timer_roundtrip.«run/0» (Dispatcher.ofTable [] 1) =
      ShenZeroTimerRoundtrip.program := by
  rfl

theorem ensures :
    concurrent (Lynx.apply Erlang.zero_timer_roundtrip.«run/0» [] 1)
      (.ok Term.true) := by
  change concurrent (Erlang.zero_timer_roundtrip.«run/0» (Dispatcher.ofTable [] 1))
    (.ok Term.true)
  rw [matches_normalized]
  exact ShenZeroTimerRoundtrip.all_runs

theorem reaches :
    reachable (Lynx.apply Erlang.zero_timer_roundtrip.«run/0» [] 1)
      (.ok Term.true) := by
  change reachable (Erlang.zero_timer_roundtrip.«run/0» (Dispatcher.ofTable [] 1))
    (.ok Term.true)
  rw [matches_normalized]
  exact ShenZeroTimerRoundtrip.terminal_run

end LynxTest.ZeroTimerGenerated

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ZeroTimerGenerated
