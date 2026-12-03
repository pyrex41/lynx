import LynxTest.SpawnTrace
import LynxTest.SpawnSendAllRuns
import LynxTest.ProofAudit

/-! Exact port: the generated `spawn_send_probe:run/0` captures the root PID,
spawns one child that sends the literal atom `hello`, and receives that atom,
returning `true`. The portable model instead returns the message. Two initial
internal runtime steps have no portable counterpart; the remaining six events
are exactly the portable witness's runtime event mapping. This is not a
translator-parity theorem for arbitrary programs. -/
namespace LynxTest.SpawnWitnessBinding

open Lynx Lynx.Concurrent LynxTest.SpawnTrace
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference Lynx.Shen.ConcurrentRefinement

def generated : Result :=
  Erlang.spawn_send_probe.«run/0» (Dispatcher.ofTable Erlang.program.fun_table 3)

def choices : List Choice :=
  .mk .spawn 0 0 :: .mk .spawn 0 0 :: witness

def events : List Lynx.Concurrent.Event :=
  .internal [] :: .internal [] :: witness.map (runtimeEvent (.atom "hello") ∘ Choice.action)

def last : Config Term :=
  ((runtimeReplay choices (.start {} generated (fun _ _ => 0))).getD
    ([], .start {} generated (fun _ _ => 0))).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generated_exact :
    runtimeReplay choices (.start {} generated (fun _ _ => 0)) = some (events, last) := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generated_terminal : Terminal last (.ok Term.true) := by
  apply Terminal.stuck
  rfl

/-- One exact portable reference trace and the generated dispatcher's concrete
terminal run share the six mapped events. -/
theorem witness_binding :
    ∃ final, ReferenceRun (model (.atom "hello"))
        (witness.map (referenceEvent (.atom "hello") ∘ Choice.action)) final ∧
      Run (.start {} generated (fun _ _ => 0)) events last ∧
      Terminal last (.ok Term.true) := by
  obtain ⟨final, runtimeLast, check⟩ := witness_checks (.atom "hello")
  exact ⟨final, check_reference_sound _ _ _ _ check,
    runtimeReplay_sound _ _ _ _ generated_exact, generated_terminal⟩

theorem generated_reachable : reachable generated (.ok Term.true) :=
  reachable_of_run generated (runtimeReplay_sound _ _ _ _ generated_exact) generated_terminal

end LynxTest.SpawnWitnessBinding

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.SpawnWitnessBinding
