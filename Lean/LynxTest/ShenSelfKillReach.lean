module

public import LynxTest.ShenSelfKillDispatch
public import LynxTest.ShenSelfKillBinding
public import Lynx.Concurrent.Reduction
meta import Lynx.Concurrent
meta import LynxTest.ShenGeneratedSelfKill
meta import LynxTest.ProofAudit

@[expose] public section
namespace LynxTest.ShenSelfKillReach

open Lynx Lynx.Concurrent LynxTest.ShenGeneratedSelfKill

def initial : Config Term :=
  .start {} (Lynx.apply «self_kill_is_final:ensures/0» fun_table 2)

def firstEvents : Nat → Config Term → List Event
  | 0, _ => []
  | n + 1, config =>
      match config.successors.head? with
      | none => []
      | some (event, next) => event :: firstEvents n next

def firstConfig : Nat → Config Term → Config Term
  | 0, config => config
  | n + 1, config =>
      match config.successors.head? with
      | none => config
      | some (_, next) => firstConfig n next

/-- The deterministic diagnostic walk is itself a valid run; this does not
assert that other schedules are impossible. -/
theorem first_run (n : Nat) (config : Config Term) :
    Run config (firstEvents n config) (firstConfig n config) := by
  induction n generalizing config with
  | zero => exact .refl
  | succ n ih =>
    cases h : config.successors with
    | nil => simpa [firstEvents, firstConfig, h] using (Run.refl : Run config [] config)
    | cons head rest =>
      obtain ⟨event, next⟩ := head
      simp only [firstEvents, firstConfig, h, List.head?_cons]
      exact .step (by simp [Step, h]) (ih next)

/-- The exact translated closed program has a run reaching the synchronous
self-exit request. This is an existence result, separate from the all-runs
safety theorem. -/
theorem generated_reaches_exit :
    Run initial
      [.internal [], .internal [], .request [] (.trapExit true) (some (.atom "false")),
       .spawn [] [1], .internal [1],
       .request [1] (.exit [1] (.atom "alma") true) none]
      (firstConfig 6 initial) := by
  have events : firstEvents 6 initial =
      [.internal [], .internal [], .request [] (.trapExit true) (some (.atom "false")),
       .spawn [] [1], .internal [1],
       .request [1] (.exit [1] (.atom "alma") true) none] := by
    rfl
  rw [← events]
  exact first_run 6 initial

/-- The isolated whitelist's selected closed program has this run as well.
The selector's JSON-to-generated-program correspondence is still a separate
obligation. -/
theorem selected_reaches_exit (input : Lean.Json)
    (program : LynxTest.ShenSelfKillBinding.FrozenProgram)
    (accepted : LynxTest.ShenSelfKillBinding.decode input = some program) :
    Run (.start {} (Lynx.apply program.program program.table program.depth))
      [.internal [], .internal [], .request [] (.trapExit true) (some (.atom "false")),
       .spawn [] [1], .internal [1],
       .request [1] (.exit [1] (.atom "alma") true) none]
      (firstConfig 6 initial) := by
  have h := LynxTest.ShenSelfKillBinding.decoded_eq_frozen input program accepted
  subst program
  exact generated_reaches_exit

end LynxTest.ShenSelfKillReach

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReach
