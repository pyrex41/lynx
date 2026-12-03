import Lynx
import Lynx.Runner.Elab
import LynxTest.ProofAudit

/-! The normalized runtime shape of a child sending a literal atom to its
captured parent, which receives that same atom. This is not a translator-parity
claim. -/
namespace LynxTest.SpawnLiteralGeneral

open Lynx

def program (message : String) : Result :=
  .get fun env =>
    .schedule {} (.send env.currentPid (.atom message) (.ok (.atom message))) fun _ =>
      .receive .infinity (fun _ value =>
        match value with
        | .atom actual => if actual = message then some (() : Unit) else none
        | _ => none) fun
          | some () => .ok .true
          | none => .ok .true

theorem literal_matches (message : String) :
    (if message = message then some (() : Unit) else none) = some () := by
  simp

/- The uncanceled check transports a zero-elapsed exploration to all elapsed
functions; its acceptance predicate checks the exact returned outcome. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_runs (message : String) :
    concurrent (program message) (.ok Term.true) := by
  apply concurrent_of_check _ Outcome.isTrue 20
  · apply Concurrent.Checked.uncanceled
    cbv
  · intro outcome accepted
    exact Outcome.eq_of_isTrue accepted

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.SpawnLiteralGeneral

end LynxTest.SpawnLiteralGeneral
