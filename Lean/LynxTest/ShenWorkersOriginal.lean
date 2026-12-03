module

public import Lynx
public import Lynx.Modules.Erlang.erlang
import Lynx.Runner.Elab
meta import LynxTest.ProofAudit

@[expose] public section

/- Runner-rendered definitions from Shen/tests/fixtures/workers_original_request.json.
   The fixture preserves both original closures and both nested receives. This is
   a kernel proof of the Lynx runtime, not acceptance by the Shen checker. -/
namespace Elixir.WorkersProofsTest

set_option «match».ignoreUnusedAlts true

def «sum_workers/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let «_v_parent@1» ← Erlang.erlang.«self/0» lynxDispatch
  let _1 ←
    pure
        (Lynx.Term.function Bool.false "Elixir.WorkersProofsTest" "-sum_workers/0-fun-0-" 0
          #[«_v_parent@1»])
  let _ ← Erlang.erlang.«spawn/1» lynxDispatch _1
  let _2 ←
    pure
        (Lynx.Term.function Bool.false "Elixir.WorkersProofsTest" "-sum_workers/0-fun-1-" 0
          #[«_v_parent@1»])
  let _ ← Erlang.erlang.«spawn/1» lynxDispatch _2
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
      Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
        (fun (_lynxReceiveEnv : Lynx.Environment) (_6 : Lynx.Term) =>
          (match _6 with
            | _6 => Option.some _6 :
            Option Lynx.Term))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | _6 =>
              match lynxDispatch with
              | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
                Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
                  (fun (_lynxReceiveEnv : Lynx.Environment) (_3 : Lynx.Term) =>
                    (match _3 with
                      | _3 => Option.some _3 :
                      Option Lynx.Term))
                  (fun
                    | Option.some lynxReceived =>
                      match lynxReceived with
                      | _3 => Lynx.Result.ofExcept (Erlang.erlang.«+/2» _6 _3)
                    | Option.none => pure (Lynx.Term.atom "true"))
              | _ => Lynx.Result.error Lynx.Exception.exhausted
          | Option.none => pure (Lynx.Term.atom "true"))
    | _ => Lynx.Result.error Lynx.Exception.exhausted)

def «-sum_workers/0-fun-0-/1» (lynxDispatch : Lynx.Dispatcher) («_v_parent@1» : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  Erlang.erlang.«send/2» lynxDispatch «_v_parent@1» (Lynx.Term.integer 1)

def «-sum_workers/0-fun-1-/1» (lynxDispatch : Lynx.Dispatcher) («_v_parent@1» : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  Erlang.erlang.«send/2» lynxDispatch «_v_parent@1» (Lynx.Term.integer 2)

def «sum_workers_is_three:ensures/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let _0 ← «sum_workers/0» lynxDispatch
  Lynx.Result.ofExcept (Erlang.erlang.«==/2» _0 (Lynx.Term.integer 3))

end Elixir.WorkersProofsTest

namespace LynxTest.ShenWorkersOriginal

def fun_table : Lynx.Term.FunTable :=
  [Lynx.Term.FunDef.mk "Elixir.WorkersProofsTest" "-sum_workers/0-fun-0-" 0
      (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
        match (captures).toList, (args).toList with
        | [vcap1], [] => Elixir.WorkersProofsTest.«-sum_workers/0-fun-0-/1» lynxDispatch vcap1
        | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))),
    Lynx.Term.FunDef.mk "Elixir.WorkersProofsTest" "-sum_workers/0-fun-1-" 0
      (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
        match (captures).toList, (args).toList with
        | [vcap1], [] => Elixir.WorkersProofsTest.«-sum_workers/0-fun-1-/1» lynxDispatch vcap1
        | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_runs :
    Lynx.concurrent
      (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table 2)
      (.ok (.atom "true")) := by
  exact Lynx.concurrent_of_check
    (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table 2)
    Lynx.Outcome.isTrue 64 (by lynx_kernel) fun _ => Lynx.Outcome.eq_of_isTrue

theorem original_law :
    ∃ depth, Lynx.concurrent
      (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table depth)
      (.ok (.atom "true")) :=
  ⟨2, all_runs⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem terminal_run :
    Lynx.reachable
      (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table 2)
      (.ok (.atom "true")) :=
  Lynx.reachable_of_schedule
    (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table 2)
    Lynx.Outcome.isTrue (fun _ _ => 0) (schedule := List.replicate 13 0) (by decide +kernel)
    (fun _ accepted => Lynx.Outcome.eq_of_isTrue accepted)

/- `checkFrom` follows every successor without sleep-set reduction. On the
   pinned macOS Lean build, compiling this file plus this check took 5.55 s
   wall time and about 1.61 GB maximum resident memory; this is not a count of
   distinct configurations. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive_without_por :
    Lynx.Concurrent.checkFrom Lynx.Outcome.isTrue 64
      (Lynx.Concurrent.Config.start {}
        (Lynx.apply Elixir.WorkersProofsTest.«sum_workers_is_three:ensures/0» fun_table 2)) =
      true := by decide +kernel

end LynxTest.ShenWorkersOriginal

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenWorkersOriginal.all_runs
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenWorkersOriginal.original_law
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenWorkersOriginal.terminal_run
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenWorkersOriginal.exhaustive_without_por
