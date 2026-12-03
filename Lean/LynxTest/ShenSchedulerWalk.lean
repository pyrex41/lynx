import Lynx.Shen.SchedulerWalk
import LynxTest.ProofAudit

namespace LynxTest.ShenSchedulerWalk

open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.SchedulerWalk
open Lynx.Shen.SchedulerCompleteness

private def running : Config :=
  ⟨1, [⟨0, [], [.returnValue (.literal (.atom "ok"))], [], [], .running⟩]⟩

private def unsupported : Config :=
  ⟨1, [⟨0, [], [.returnValue (.variable "missing")], [], [], .running⟩]⟩

private def stuck : Config := ⟨1, [⟨0, [], [.receive "x" .any], [], [], .running⟩]⟩

example : (match walk 0 running [] with | [.cutoff _ []] => true | _ => false) = true := by decide
example : (match walk 0 stuck [] with | [.deadlock _ []] => true | _ => false) = true := by decide
example : (match walk 0 unsupported [] with | [.cutoff _ []] => true | _ => false) = true := by decide
example : (match walk 1 unsupported [] with | [.blocked _ []] => true | _ => false) = true := by decide
example : (match walk 1 running [] with | [.terminal _ [.exit 0 (.atom "ok")]] => true | _ => false) = true := by decide

example {last events} (run : Run oracle running events last) (done : finished last = true) :
    (fun _ : List Process => true) last.processes = true :=
  walk_run (fuel := 1) (fun _ => true) (by decide) run done

end LynxTest.ShenSchedulerWalk

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SchedulerWalk
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSchedulerWalk
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SchedulerWalk.walk_eq_explore
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SchedulerWalk.walk_run
