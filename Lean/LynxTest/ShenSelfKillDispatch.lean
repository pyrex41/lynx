module

public import LynxTest.ShenGeneratedSelfKill
meta import LynxTest.ProofAudit

/-! Isolated checks of the two generated closure entries and the receive guard.
These do not establish correspondence with the external JSON parser. -/
@[expose] public section
namespace LynxTest.ShenSelfKillDispatch

open Lynx LynxTest.ShenGeneratedSelfKill

theorem dispatch_kill (capture : Term) (depth : Nat) :
    (Dispatcher.ofTable fun_table (depth + 1)).call
      (.function false "Elixir.SelfKillProofsTest" "-self_kill/0-fun-0-" 0 #[capture]) #[] =
    «-self_kill/0-fun-0-/1» (Dispatcher.ofTable fun_table depth) capture := by
  simp [Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find, fun_table]

theorem dispatch_signal (capture : Term) (depth : Nat) :
    (Dispatcher.ofTable fun_table (depth + 1)).call
      (.function false "Elixir.SelfKillProofsTest" "-self_signal/0-fun-0-" 0 #[capture]) #[] =
    «-self_signal/0-fun-0-/1» (Dispatcher.ofTable fun_table depth) capture := by
  simp [Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find, fun_table]

/-- The closure body rejects an incorrect number of captures. -/
theorem dispatch_kill_bad_capture (depth : Nat) :
    (Dispatcher.ofTable fun_table (depth + 1)).call
      (.function false "Elixir.SelfKillProofsTest" "-self_kill/0-fun-0-" 0 #[]) #[] =
    .error (.error (.atom "badarg")) := by
  simp [Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find, fun_table]

/-- The generated receive guard tests exact Erlang comparison of the sender
and the captured child, not just the `EXIT` tag. -/
theorem guard_sender_equality (sender child : Term) :
    Erlang.erlang.«=:=/2» sender child =
      .ok (if Term.compareExact (Term.fuel sender child) sender child = .eq
        then Term.true else Term.false) := by
  simp [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide]

/-- The guard's two boolean branches as emitted by the Lean renderer. -/
def guardBranch (sender child : Term) : Result Term :=
  match Erlang.erlang.«=:=/2» sender child with
  | .ok (.atom "true") => .ok (.atom "true")
  | .ok (.atom "false") => .ok (.atom "false")
  | _ => .error (.error (.atom "badarg"))

theorem guardBranch_exact (sender child : Term) :
    guardBranch sender child =
      .ok (if Term.compareExact (Term.fuel sender child) sender child = .eq
        then .atom "true" else .atom "false") := by
  by_cases h : Term.compareExact (Term.fuel sender child) sender child = .eq <;>
    simp [guardBranch, guard_sender_equality, h, Term.true, Term.false]

end LynxTest.ShenSelfKillDispatch

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillDispatch
