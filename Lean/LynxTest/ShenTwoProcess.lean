import LynxTest.ProofAudit
import Lynx.Shen.ConcurrentMachine
import Lynx.Shen.ConcurrentRefinement
import Lynx
import Lynx.Runner.Elab

namespace LynxTest.ShenTwoProcess

open Lynx Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement Lynx.Shen.ConcurrentReference

/-! One closed, timer-free two-process witness, not a general simulation.
The Shen model records the returned value in `exit`; Lynx records the normal
exit reason instead. The leading Lynx internal step prepares the spawn. -/

private def message : Value := .atom "hello"

private def model : Lynx.Shen.ConcurrentMachine.Config :=
  ⟨1, [⟨0, [], [.spawn "child" [.send "sent" (.literal (.pid 0)) (.literal message),
    .returnValue (.literal message)], .receive "received" .any,
    .returnValue (.variable "received")], [], [], .running⟩]⟩

private def program : Lynx.Result :=
  .schedule {} (.send [] (term message) (.ok (term message))) fun _ =>
    .receive .infinity (fun _ value => some value) fun value =>
      match value with
      | some value => .ok value
      | none => .error .exhausted

private def exactHello : Lynx.Outcome Lynx.Term → Bool
  | .ok (.atom "hello") => true
  | _ => false

private def runtimeTrace : List Nat → Lynx.Concurrent.Config Lynx.Term → Option (List Lynx.Concurrent.Event)
  | [], _ => some []
  | i :: rest, config =>
    match config.successors[i]? with
    | none => none
    | some (event, next) => (runtimeTrace rest next).map (event :: ·)

private def portableTrace : List Lynx.Shen.ConcurrentMachine.Event :=
  [.spawn 0 1, .send 1 0 message, .handle 0 1 message, .receive 0 message,
   .exit 0 message, .exit 1 message]

private def finalModel : Lynx.Shen.ConcurrentMachine.Config :=
  match (explore oracle 6 model []).head? with
  | some (.terminal final _) => final
  | _ => model

/-- Interpret only the events of this closed fragment; unknown events are not
claimed to be simulated. The child has the concrete path `[1]` here. -/
private def encode : Lynx.Shen.ConcurrentMachine.Event → List Lynx.Concurrent.Event
  | .spawn 0 1 => [.spawn [] [1]]
  | .send 1 0 v => [.send [1] [] (term v)]
  | .handle 0 1 v => [.handle [] ⟨[1], .message (term v)⟩]
  | .receive 0 v => [.receive [] (term v)]
  | .exit 0 _ => [.exit [] (.atom "normal")]
  | .exit 1 _ => [.exit [1] (.atom "normal")]
  | _ => []

theorem model_schedule :
    Derives oracle 6 model [] (.terminal finalModel portableTrace) := by
  apply (concrete_explore_iff 6 model [] _).mp
  exact List.Mem.head _

theorem model_outcomes :
    finalModel.processes.map (·.status) = [.done message, .done message] := by
  rfl

theorem runtime_schedule_events :
    runtimeTrace [0,0,0,0,0,0,0] (.start {} program (fun _ _ => 0)) =
      some (.internal [] :: portableTrace.flatMap encode) := by
  rfl

theorem runtime_reaches : Lynx.reachable program (.ok (term message)) :=
  Lynx.reachable_of_schedule program exactHello (fun _ _ => 0) (schedule := [0,0,0,0,0,0,0]) (by decide)
    (by
      intro result h
      cases result with
      | deadlock => simp [exactHello] at h
      | error e => cases e <;> simp [exactHello] at h
      | ok value =>
        cases value <;> simp [exactHello] at h
        case atom name =>
          split at h <;> simp_all [message, term])

end LynxTest.ShenTwoProcess

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenTwoProcess
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenTwoProcess.model_schedule
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenTwoProcess.model_outcomes
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenTwoProcess.runtime_schedule_events
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenTwoProcess.runtime_reaches
    #[``propext, ``Classical.choice, ``Quot.sound]
