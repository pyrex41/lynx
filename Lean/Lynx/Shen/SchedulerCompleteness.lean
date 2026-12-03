module

public import Lynx.Shen.ConcurrentReference

/-! Scheduler-independent exhaustion for the same four frontier cases as
`cc.walk`. This is parametric over *all* states and branches, not the
single-root instruction fragment. It does not establish that Shen's evaluator
implements this machine, or that its transitions cover OTP. -/

namespace Lynx.Shen.SchedulerCompleteness

open Lynx.Shen.ConcurrentReference

variable {S E R : Type} (m : Machine S E R)

/-- A run may advance only from an unfinished state, along an enumerated step. -/
public inductive Run : S → List E → S → Prop where
  | refl (state) : Run state [] state
  | step {state next last event events} :
      m.finished state = false → Branch.step event next ∈ m.steps state →
      Run next events last → Run state (event :: events) last

/-- A universal result rejects deadlocks, cutoffs, and unsupported branches.
In particular, an incomplete search cannot establish a property vacuously. -/
@[expose] public def good (p : S → Bool) : ConcurrentReference.Outcome S E R → Bool
  | .terminal s _ => p s
  | _ => false

@[expose] public def check (fuel : Nat) (state : S) (p : S → Bool) : Bool :=
  (explore m fuel state []).all (good p)

public theorem verdict_child {fuel state next event trace p}
    (verdict : ∀ leaf, leaf ∈ explore m (fuel + 1) state trace → good p leaf = true)
    (unfinished : m.finished state = false)
    (enabled : Branch.step event next ∈ m.steps state) :
    ∀ leaf, leaf ∈ explore m fuel next (event :: trace) → good p leaf = true := by
  intro leaf member
  apply verdict leaf
  apply (explore_iff_derives m _ _ _ _).2
  exact .step fuel state trace event next leaf unfinished enabled
    ((explore_iff_derives m _ _ _ _).1 member)

/-- Every finished run is covered, even if it is longer than the chosen fuel:
in that case its frontier would be a rejected cutoff. -/
public theorem verdict_run {state last events} (run : Run m state events last)
    (finished : m.finished last = true) :
    ∀ fuel trace p, (∀ leaf, leaf ∈ explore m fuel state trace → good p leaf = true) →
      p last = true := by
  induction run with
  | refl state =>
    intro fuel trace p verdict
    have leaf := verdict (.terminal state trace.reverse)
      ((explore_iff_derives m _ _ _ _).2 (.terminal fuel state trace finished))
    exact leaf
  | @step state next last event events unfinished enabled tail ih =>
    intro fuel trace p verdict
    cases fuel with
    | zero =>
      have nonempty : m.steps state ≠ [] := by
        intro empty
        rw [empty] at enabled
        simp at enabled
      have leaf := verdict (.cutoff state trace.reverse)
        ((explore_iff_derives m _ _ _ _).2 (.cutoff state trace unfinished nonempty))
      cases leaf
    | succ fuel =>
      exact ih finished fuel (event :: trace) p
        (verdict_child m verdict unfinished enabled)

public theorem check_run {fuel state p last events}
    (checked : check m fuel state p = true) (run : Run m state events last)
    (finished : m.finished last = true) : p last = true := by
  apply verdict_run m run finished fuel [] p
  exact fun leaf member => List.all_eq_true.mp checked leaf member

/-- Unsupported alternatives reject the verdict even when another branch
returns successfully. -/
public theorem unsupported_rejected {fuel state trace reason p}
    (unfinished : m.finished state = false)
    (enabled : Branch.unsupported reason ∈ m.steps state) :
    ¬ (∀ leaf, leaf ∈ explore m (fuel + 1) state trace → good p leaf = true) := by
  intro verdict
  have leaf := verdict (.blocked reason trace.reverse)
    ((explore_iff_derives m _ _ _ _).2 (.blocked fuel state trace reason unfinished enabled))
  cases leaf

end Lynx.Shen.SchedulerCompleteness
