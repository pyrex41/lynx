module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public meta import LynxTest.ProofAudit

/-! Generated from `spawn_send_probe.erl` through the captured
`spawn_send_request.json` and the Lean runner. The two generated modules are
concatenated here, with their namespaces and dispatcher unchanged. The Erlang
program captures `self()` in a spawned closure, sends `hello` to that parent,
and receives it before returning `true`. -/

@[expose] public section

namespace Erlang.spawn_send_probe

section

set_option «match».ignoreUnusedAlts true

def «run/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let vParent ← Erlang.erlang.«self/0» lynxDispatch
  let _1 ← pure (Lynx.Term.function Bool.false "spawn_send_probe" "-run/0-fun-0-" 0 #[vParent])
  let _ ← Erlang.erlang.«spawn/1» lynxDispatch _1
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
      Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
        (fun (_lynxReceiveEnv : Lynx.Environment) (_2 : Lynx.Term) =>
          (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Unit)
            match _2 with
            | Lynx.Term.atom "hello" => Option.some ()
            | _ => lynxReceiveNext () :
            Option Unit))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | () => pure (Lynx.Term.atom "true")
          | Option.none => pure (Lynx.Term.atom "true"))
    | _ => Lynx.Result.error Lynx.Exception.exhausted)

def «-run/0-fun-0-/1» (lynxDispatch : Lynx.Dispatcher) (vParent : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  Erlang.erlang.«send/2» lynxDispatch vParent (Lynx.Term.atom "hello")

end

end Erlang.spawn_send_probe

namespace Erlang.program

section

set_option «match».ignoreUnusedAlts true

def fun_table : Lynx.Term.FunTable :=
  [Lynx.Term.FunDef.mk "spawn_send_probe" "-run/0-fun-0-" 0
      (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
        match (captures).toList, (args).toList with
        | [vcap1], [] => Erlang.spawn_send_probe.«-run/0-fun-0-/1» lynxDispatch vcap1
        | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))]

private theorem fun_table.sorted : Lynx.Dispatcher.sorted fun_table = true := by decide +kernel

private theorem «spawn_send_probe:-run/0-fun-0-/0».entry :
    Lynx.Dispatcher.find fun_table "spawn_send_probe" "-run/0-fun-0-" 0 =
      some
        (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [vcap1], [] => Erlang.spawn_send_probe.«-run/0-fun-0-/1» lynxDispatch vcap1
          | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 0) fun_table.sorted rfl

@[simp]
theorem «spawn_send_probe:-run/0-fun-0-/0».call (depth : Nat) {external : Bool}
    (vcap1 : Lynx.Term) :
    Lynx.Dispatcher.call (Lynx.Dispatcher.ofTable fun_table (depth + 1))
        (Lynx.Term.function external "spawn_send_probe" "-run/0-fun-0-" 0 #[vcap1]) #[] =
      Erlang.spawn_send_probe.«-run/0-fun-0-/1» (Lynx.Dispatcher.ofTable fun_table depth) vcap1 :=
  Lynx.Dispatcher.call_effectful (table := fun_table) (external := external) (depth := depth)
    (module := "spawn_send_probe") (name := "-run/0-fun-0-") (arity := 0) (captures := #[vcap1])
    (arguments := #[]) «spawn_send_probe:-run/0-fun-0-/0».entry (by rfl)

end

end Erlang.program

namespace LynxTest.SpawnSendAllRuns

open Lynx

/- Check the unreduced transition tree as well: this does not collapse commuting
   schedules, including the child's exit before or after the root's remaining
   steps and completion. No timer is present, so elapsed is arbitrary. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generated_full_tree (elapsed : Lynx.PID → Nat → Nat) :
    Lynx.Concurrent.checkFrom Lynx.Outcome.isTrue 20
      (.start {} (Erlang.spawn_send_probe.«run/0»
        (Lynx.Dispatcher.ofTable Erlang.program.fun_table 3)) elapsed) = true := by
  lynx_kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generated_all_runs :
    Lynx.concurrent
      (Erlang.spawn_send_probe.«run/0» (Lynx.Dispatcher.ofTable Erlang.program.fun_table 3))
      (.ok Lynx.Term.true) := by
  apply Lynx.concurrent_of_check _ Lynx.Outcome.isTrue 20
  · lynx_kernel
  · intro outcome accepted
    exact Lynx.Outcome.eq_of_isTrue accepted

end LynxTest.SpawnSendAllRuns

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.SpawnSendAllRuns.generated_all_runs
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.SpawnSendAllRuns.generated_full_tree
