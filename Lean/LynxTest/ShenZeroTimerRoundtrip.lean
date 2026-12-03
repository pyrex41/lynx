import Lynx
import Lynx.Modules.Erlang.erlang
import Lynx.Runner.Elab
import LynxTest.ProofAudit

/-! A closed zero-delay relative timer addressed to self. This uses the actual
runtime BIFs; the receive is the normalized literal-match runtime shape, not a
claim about translation of a particular Erlang source file. -/
namespace LynxTest.ShenZeroTimerRoundtrip

open Lynx Erlang.erlang

def dispatcher : Dispatcher := Dispatcher.ofTable [] 1

def program : Result := do
  let self ← «self/0» dispatcher
  let _ ← «send_after/3» dispatcher (.integer 0) self (.atom "tick")
  .receive .infinity (fun _ message =>
    match message with
    | .atom "tick" => some (() : Unit)
    | _ => none) fun
      | some () => .ok .true
      | none => .ok .true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_runs : concurrent program (.ok Term.true) := by
  apply concurrent_of_check _ Outcome.isTrue 32
  · apply Concurrent.Checked.uncanceled
    cbv
  · intro outcome accepted
    exact Outcome.eq_of_isTrue accepted

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem terminal_run : reachable program (.ok Term.true) :=
  reachable_of_schedule program Outcome.isTrue (fun _ _ => 0) (by lynx_witness)
    (fun _ accepted => Outcome.eq_of_isTrue accepted)

end LynxTest.ShenZeroTimerRoundtrip

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenZeroTimerRoundtrip
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_sound_uncanceled
  LynxTest.ProofAudit.checkDeclaration ``Lynx.reachable_of_schedule
