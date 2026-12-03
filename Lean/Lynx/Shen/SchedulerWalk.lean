module

public import Lynx.Shen.SchedulerCompleteness
public import Lynx.Shen.ConcurrentMachine

/-! An equation-level model of `cc.walk` in `Shen/shen/concurrent.shen`
(lines defining `cc.walk`, `cc.frontier`, and `cc.walk-steps`). This is not a
proof about execution of Shen: the source-to-model link is manual. In
particular, `choices` and `finished` are the Lean oracle, not proven equal to
Shen's `cc.steps` and `cc.finished?`. Fuel is restricted to natural numbers;
for these, Shen's `<= Fuel 0` and subtraction agree with the cases below.

The Lean oracle supports running/done processes only, not the source's exited
and persistent entries. Terminal output projects away the configuration's
next PID, as the Shen equation does. -/

namespace Lynx.Shen.SchedulerWalk

open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.SchedulerCompleteness

public inductive Result where
  | terminal (processes : List Process) (trace : List Event)
  | deadlock (state : Config) (trace : List Event)
  | cutoff (state : Config) (trace : List Event)
  | blocked (reason : String) (trace : List Event)
  deriving Repr

@[expose] public def project : ConcurrentReference.Outcome Config Event String → Result
  | .terminal state trace => .terminal state.processes trace
  | .deadlock state trace => .deadlock state trace
  | .cutoff state trace => .cutoff state trace
  | .blocked reason trace => .blocked reason trace

/-- The three source equations, written as one structural recursion on fuel.
The empty-frontier case precedes the fuel check, as in `cc.frontier`. -/
@[expose] public def walk : Nat → Config → List Event → List Result
  | fuel, state, trace =>
    if finished state then [.terminal state.processes trace.reverse]
    else match choices state with
      | [] => [.deadlock state trace.reverse]
      | branches@(_ :: _) =>
        match fuel with
        | 0 => [.cutoff state trace.reverse]
        | fuel + 1 => branches.flatMap fun branch =>
          match branch with
          | .step event next => walk fuel next (event :: trace)
          | .unsupported reason => [.blocked reason trace.reverse]

/-- The executable equation model is exactly the generic explorer after the
terminal projection, including order, duplicates, blocked leaves and cutoffs. -/
public theorem walk_eq_explore (fuel : Nat) (state : Config) (trace : List Event) :
    walk fuel state trace = (ConcurrentReference.explore oracle fuel state trace).map project := by
  induction fuel generalizing state trace with
  | zero =>
    simp only [walk, ConcurrentReference.explore, oracle]
    split <;> simp_all [project]
    split <;> simp_all [project]
  | succ fuel ih =>
    by_cases done : finished state = true
    · rw [walk, ConcurrentReference.explore]
      simp [oracle, done, project]
    · cases branches : choices state with
      | nil =>
        rw [walk, ConcurrentReference.explore]
        simp [oracle, done, branches, project]
      | cons first rest =>
        rw [walk, ConcurrentReference.explore]
        simp only [oracle, done, Bool.false_eq_true, ↓reduceIte, branches, List.map_flatMap]
        congr 1
        funext branch
        cases branch with
        | step event next => exact ih next (event :: trace)
        | unsupported reason => simp [project]

/-- A verdict on projected terminal process lists covers every finished oracle
run, regardless of its length: insufficient fuel makes the verdict false. -/
public theorem walk_run {fuel state last events}
    (p : List Process → Bool)
    (checked : (walk fuel state []).all (fun result => match result with
      | .terminal processes _ => p processes
      | _ => false) = true)
    (run : Run oracle state events last) (done : finished last = true) :
    p last.processes = true := by
  have check' : check oracle fuel state (fun s => p s.processes) = true := by
    apply List.all_eq_true.mpr
    intro leaf member
    have h := List.all_eq_true.mp checked (project leaf) (by
      rw [walk_eq_explore]
      exact List.mem_map.mpr ⟨leaf, member, rfl⟩)
    cases leaf <;> exact h
  exact check_run oracle check' run done

end Lynx.Shen.SchedulerWalk
