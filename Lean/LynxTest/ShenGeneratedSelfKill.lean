module

public import Lynx
public import Lynx.Modules.Erlang.erlang
import Lynx.Runner.Elab
meta import LynxTest.ProofAudit

@[expose] public section

/- The definitions below are the self-kill slice rendered by Lynx-Runner from
   Shen/tests/fixtures/self_kill_original_request.json. The table retains both
   entries from the request; the original law uses depth 2 and fuel 64. -/
namespace LynxTest.ShenGeneratedSelfKill

set_option «match».ignoreUnusedAlts true

def «self_kill/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let «_v_parent@1» ← Erlang.erlang.«self/0» lynxDispatch
  let _ ← Erlang.erlang.«process_flag/2» lynxDispatch (Lynx.Term.atom "trap_exit") (Lynx.Term.atom "true")
  let _2 ← pure (Lynx.Term.function Bool.false "Elixir.SelfKillProofsTest" "-self_kill/0-fun-0-" 0 #[«_v_parent@1»])
  let «_v_child@1» ← Erlang.erlang.«spawn_link/1» lynxDispatch _2
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
      Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
        (fun (_lynxReceiveEnv : Lynx.Environment) (_5 : Lynx.Term) =>
          (let lynxReceiveNext := fun (_ : Unit) =>
              (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option (Sum Unit Unit))
                match _5 with
                | Lynx.Term.tuple ⟨[Lynx.Term.atom "EXIT", _4, Lynx.Term.atom "alma"]⟩ =>
                  match (Lynx.Result.toExceptRead
                    (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _4 «_v_child@1»)) _lynxReceiveEnv
                    (by simp (config := { maxDischargeDepth := 64 }))) with
                  | Except.ok (Lynx.Term.atom "true") => Option.some (Sum.inr ())
                  | _ => lynxReceiveNext ()
                | _ => lynxReceiveNext () : Option (Sum Unit Unit))
            match _5 with
            | Lynx.Term.atom "survived" => Option.some (Sum.inl ())
            | _ => lynxReceiveNext () : Option (Sum Unit Unit)))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | Sum.inl () => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "oops"))
            | Sum.inr () => pure (Lynx.Term.atom "ok")
          | Option.none => pure (Lynx.Term.atom "true"))
    | _ => Lynx.Result.error Lynx.Exception.exhausted)

def «-self_kill/0-fun-0-/1» (lynxDispatch : Lynx.Dispatcher) («_v_parent@1» : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _1 ← Erlang.erlang.«self/0» lynxDispatch
  let _ ← Erlang.erlang.«exit/2» lynxDispatch _1 (Lynx.Term.atom "alma")
  Erlang.erlang.«send/2» lynxDispatch «_v_parent@1» (Lynx.Term.atom "survived")

def «-self_signal/0-fun-0-/1» (lynxDispatch : Lynx.Dispatcher) («_v_parent@1» : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _1 ← Erlang.erlang.«self/0» lynxDispatch
  let _ ← Erlang.erlang.«exit_signal/2» lynxDispatch _1 (Lynx.Term.atom "alma")
  Erlang.erlang.«send/2» lynxDispatch «_v_parent@1» (Lynx.Term.atom "survived")

def «self_kill_is_final:ensures/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let _0 ← «self_kill/0» lynxDispatch
  Lynx.Result.ofExcept (Erlang.erlang.«==/2» _0 (Lynx.Term.atom "ok"))

def fun_table : Lynx.Term.FunTable :=
  [Lynx.Term.FunDef.mk "Elixir.SelfKillProofsTest" "-self_kill/0-fun-0-" 0
      (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
        match (captures).toList, (args).toList with
        | [vcap1], [] => «-self_kill/0-fun-0-/1» lynxDispatch vcap1
        | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))),
    Lynx.Term.FunDef.mk "Elixir.SelfKillProofsTest" "-self_signal/0-fun-0-" 0
      (Lynx.Term.FunEntry.effectful fun lynxDispatch => fun captures args =>
        match (captures).toList, (args).toList with
        | [vcap1], [] => «-self_signal/0-fun-0-/1» lynxDispatch vcap1
        | _, _ => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))]

/-- The actual translated expectation and closure table pass the bounded
    schedule-state check, for every choice of elapsed times. -/
theorem self_kill_checked :
    Lynx.Concurrent.Checked (Lynx.Outcome.isTrue ·.outcome) 64
      (Lynx.apply «self_kill_is_final:ensures/0» fun_table 2) := by
  lynx_kernel

/-- The original translated expectation holds for every terminal run. -/
theorem self_kill_is_final :
    Lynx.concurrent (Lynx.apply «self_kill_is_final:ensures/0» fun_table 2)
      (.ok (.atom "true")) := by
  exact Lynx.concurrent_of_check
    (Lynx.apply «self_kill_is_final:ensures/0» fun_table 2)
    Lynx.Outcome.isTrue 64
    self_kill_checked
    fun _ => Lynx.Outcome.eq_of_isTrue

end LynxTest.ShenGeneratedSelfKill

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenGeneratedSelfKill
