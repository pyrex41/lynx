module

public import Lynx.Shen.SingleRootSafety

/-! Kernel-checked verdicts for the bounded reference explorer. The executable
Shen explorer and translation from Core are not related by these proofs. -/

namespace Lynx.Shen.SingleRootVerdict

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSafety

/-- A successful universal verdict admits only finished states with a return
satisfying `property`. Cutoff, blocked and deadlock leaves all fail. -/
@[expose] public def goodBool (property : Config → Bool) : ConcurrentReference.Outcome Config ConcurrentMachine.Event String → Bool
  | .terminal state _ => property state
  | _ => false

@[expose] public def Good (property : Config → Bool) (leaf : ConcurrentReference.Outcome Config ConcurrentMachine.Event String) : Prop :=
  goodBool property leaf = true

@[expose] public def Verdict (fuel : Nat) (state : Config) (trace : List ConcurrentMachine.Event)
    (property : Config → Bool) : Prop :=
  ∀ leaf, leaf ∈ explore oracle fuel state trace → Good property leaf

/-- A directly reducible Boolean check of every bounded leaf. -/
@[expose] public def check (fuel : Nat) (state : Config) (property : Config → Bool) : Bool :=
  (explore oracle fuel state []).all fun leaf => goodBool property leaf

public theorem check_sound {fuel state property} (checked : check fuel state property = true) :
    Verdict fuel state [] property := by
  intro leaf member
  have every := List.all_eq_true.mp checked leaf member
  exact every

public theorem verdict_derives {fuel state trace property leaf}
    (verdict : Verdict fuel state trace property) (derived : Derives oracle fuel state trace leaf) :
    Good property leaf := verdict leaf ((concrete_explore_iff fuel state trace leaf).2 derived)

public theorem fragment_not_finished {first last action} (step : FragmentStep first action last) :
    finished (reference first) = false := by
  cases step <;> rfl

public theorem verdict_child {fuel first last action trace property}
    (verdict : Verdict (fuel + 1) (reference first) trace property)
    (step : FragmentStep first action last) :
    Verdict fuel (reference last) (action :: trace) property := by
  intro leaf member
  apply verdict_derives verdict
  exact .step fuel (reference first) trace action (reference last) leaf
    (fragment_not_finished step) (step_forward step).1
    ((concrete_explore_iff fuel (reference last) (action :: trace) leaf).1 member)

public theorem verdict_no_zero_step {first last action trace property}
    (verdict : Verdict 0 (reference first) trace property) (step : FragmentStep first action last) : False := by
  have nonempty : oracle.steps (reference first) ≠ [] := by
    intro empty
    have member := (step_forward step).1
    change Branch.step _ _ ∈ oracle.steps (reference first) at member
    rw [empty] at member
    simp at member
  have bad := verdict_derives verdict (.cutoff (reference first) trace (fragment_not_finished step) nonempty)
  exact Bool.noConfusion bad

/-- A complete, error-free explorer verdict covers every finite fragment run
that ends at an actual terminal configuration. -/
public theorem verdict_terminal_run {first last actions} (run : FragmentRun first actions last)
    (safe : SafeState first) {outcome : Lynx.Outcome Lynx.Term}
    (terminal : Terminal (runtime last) outcome) :
    ∀ fuel trace property, Verdict fuel (reference first) trace property →
      ∃ env queue mailbox result, outcome = .ok (term result) ∧
        property (reference (.stopped env queue mailbox result)) = true := by
  induction run with
  | refl logical =>
    intro fuel trace property verdict
    cases logical with
    | stopped env queue mailbox result =>
      have leaf := verdict_derives verdict (.terminal fuel (reference (.stopped env queue mailbox result)) trace (by rfl))
      have outcomeEq := terminal.outcome_eq
      have returnedEq := (returned_terminal queue mailbox result).outcome_eq
      exact ⟨env, queue, mailbox, result, outcomeEq.symm.trans returnedEq, leaf⟩
    | live env code queue mailbox =>
      have noSteps : ∀ action target, Branch.step action target ∉ choices (reference (.live env code queue mailbox)) :=
        (deadlock_iff_no_reference_step env code queue mailbox safe).1 terminal.successors_eq_nil
      have notDone : oracle.finished (reference (.live env code queue mailbox)) = false := by rfl
      cases choicesEq : choices (reference (.live env code queue mailbox)) with
      | nil =>
        have bad := verdict_derives verdict (.deadlock fuel _ trace notDone choicesEq)
        exact Bool.noConfusion bad
      | cons branch rest =>
        cases fuel with
        | zero =>
          have nonempty : oracle.steps (reference (.live env code queue mailbox)) ≠ [] := by simp [oracle, choicesEq]
          exact Bool.noConfusion (verdict_derives verdict (.cutoff _ trace notDone nonempty))
        | succ fuel =>
          cases branch with
          | step action target =>
            have member : Branch.step action target ∈ choices (reference (.live env code queue mailbox)) := by rw [choicesEq]; simp
            exact False.elim (noSteps action target member)
          | unsupported reason =>
            have member : Branch.unsupported reason ∈ oracle.steps (reference (.live env code queue mailbox)) := by simp [oracle, choicesEq]
            exact Bool.noConfusion (verdict_derives verdict (.blocked fuel _ trace reason notDone member))
  | step step tail ih =>
    intro fuel trace property verdict
    cases fuel with
    | zero => exact False.elim (verdict_no_zero_step verdict step)
    | succ fuel => exact ih (SingleRootSafety.FragmentStep.safe step safe) terminal fuel _ property (verdict_child verdict step)

/-- A terminal explorer leaf has a concrete reference run to its state. -/
public theorem terminal_leaf_run {fuel state trace target terminalTrace}
    (derived : Derives oracle fuel state trace (.terminal target terminalTrace)) :
    ∃ actions, ReferenceRun state actions target ∧ finished target = true := by
  generalize outcomeEq : ConcurrentReference.Outcome.terminal target terminalTrace = outcome at derived
  induction derived with
  | terminal _ state trace done =>
    cases outcomeEq
    exact ⟨[], .refl, done⟩
  | deadlock => cases outcomeEq
  | cutoff => cases outcomeEq
  | blocked => cases outcomeEq
  | step fuel state trace action next outcome notDone member tail ih =>
    obtain ⟨actions, run, finished⟩ := ih outcomeEq
    exact ⟨action :: actions, .step member run, finished⟩

/-- Any terminal leaf reachable in the bounded explorer witnesses an actual
Lynx run to a successful terminal result, for a supported initial fragment. -/
public theorem existential {initial : LocalState} (supported : SupportedState initial)
    {fuel target terminalTrace}
    (member : ConcurrentReference.Outcome.terminal target terminalTrace ∈
      explore oracle fuel (reference initial) []) :
    ∃ events env queue mailbox result,
      Run (runtime initial) events (runtime (.stopped env queue mailbox result)) ∧
      reference (.stopped env queue mailbox result) = target ∧
      Terminal (runtime (.stopped env queue mailbox result)) (.ok (term result)) := by
  obtain ⟨actions, run, finished⟩ := terminal_leaf_run
    ((concrete_explore_iff fuel (reference initial) [] _).1 member)
  obtain ⟨env, queue, mailbox, result, equal, actual, _, terminal⟩ :=
    oracle_terminal_forward run initial rfl supported finished
  exact ⟨actions.map event, env, queue, mailbox, result, actual, equal, terminal⟩

/-- All actual terminal runs from a safe initial state satisfy a complete
explorer verdict. No assumption is made that bounded cutoff means success. -/
public theorem universal {initial : LocalState} (safe : SafeState initial)
    (fuel : Nat) (property : Config → Bool) (verdict : Verdict fuel (reference initial) [] property)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term} (run : Run (runtime initial) events last)
    (terminal : Terminal last outcome) :
    ∃ env queue mailbox result, outcome = .ok (term result) ∧
        property (reference (.stopped env queue mailbox result)) = true := by
  obtain ⟨_, final, _, fragment, equal, _⟩ := run_reverse run initial rfl safe
  rw [← equal] at terminal
  exact verdict_terminal_run fragment safe terminal fuel [] property verdict

end Lynx.Shen.SingleRootVerdict
