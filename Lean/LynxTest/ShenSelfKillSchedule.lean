module

public import Lynx.Modules.Erlang.erlang
public import Lynx
public import Lynx.Concurrent.Reduction
import Lynx.Runner.Elab
meta import LynxTest.ProofAudit

namespace LynxTest.ShenSelfKillSchedule

open Lynx Erlang.erlang

private def worker (d : Dispatcher) : Result := do
  let me ← «self/0» d
  let _ ← «exit/2» d me (.atom "alma")
  «send/2» d (.pid []) (.atom "survived")

private def dispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "worker", arity := 0,
    entry := .effectful fun _ _ _ => worker (Dispatcher.ofTable [] 1) }] 1

private def program : Result := do
  let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
  let _ ← «spawn_link/1» dispatcher (.function false "test" "worker" 0 #[])
  .receive .infinity (fun _ m => some m) fun
    | some (.tuple #[.atom "EXIT", .pid [1], .atom "alma"]) => .ok (.atom "ok")
    | some (.atom "survived") => .error (.error (.atom "oops"))
    | _ => .error .exhausted

private def onlyOk : Outcome Term → Bool
  | .ok (.atom "ok") => true
  | _ => false

/-- The linked worker cannot send `survived` after its synchronous self exit.
This is the direct BIF-level analogue, not the translated example law. -/
theorem worker_final :
    Concurrent.check (onlyOk ·.outcome) 32 (.start {} program) = true := by
  decide +kernel

end LynxTest.ShenSelfKillSchedule

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillSchedule
