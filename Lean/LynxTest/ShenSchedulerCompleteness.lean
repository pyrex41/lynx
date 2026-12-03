import Lynx.Shen.SchedulerCompleteness
import Lynx.Shen.ConcurrentMachine
import LynxTest.ProofAudit

namespace LynxTest.ShenSchedulerCompleteness

open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.SchedulerCompleteness

-- Two independent processes race to return. Both event orders must occur.
private def race : Config :=
  ⟨2, [⟨0, [], [.returnValue (.literal (.atom "a"))], [], [], .running⟩,
       ⟨1, [], [.returnValue (.literal (.atom "b"))], [], [], .running⟩]⟩

private def traces : List (List Event) :=
  (explore oracle 2 race []).filterMap fun
    | .terminal _ trace => some trace
    | _ => none

example : traces = [[.exit 0 (.atom "a"), .exit 1 (.atom "b")],
                    [.exit 1 (.atom "b"), .exit 0 (.atom "a")]] := by decide

example : check oracle 2 race (fun _ => true) = true := by decide
example : check oracle 1 race (fun _ => true) = false := by decide

private def unsupported : Config :=
  ⟨1, [⟨0, [], [.returnValue (.variable "missing")], [], [], .running⟩]⟩

example : check oracle 1 unsupported (fun _ => true) = false := by decide

-- The generic theorem applies to every finished run of this multi-process oracle.
example {last events} (run : Run oracle race events last) (done : oracle.finished last = true) :
    (fun _ : Config => true) last = true :=
  check_run oracle (by decide : check oracle 2 race (fun _ => true) = true) run done

end LynxTest.ShenSchedulerCompleteness

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SchedulerCompleteness
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSchedulerCompleteness
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SchedulerCompleteness.verdict_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SchedulerCompleteness.check_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SchedulerCompleteness.unsupported_rejected
