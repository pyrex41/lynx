module

public import Lynx.Shen.SingleRootReplay
public import Lynx.Shen.SingleRootReplayGenerated

/-! A source-shaped Lean transcription of the restricted portable Shen replay.
The correspondence below is kernel checked between Lean definitions. It is not
an interpretation or proof of the separate Shen source or JSON transport. -/
namespace Lynx.Shen.SingleRootPortableReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReplay

/-- The generated branch table is the first two entries of a list. -/
public theorem generated_pick_eq {α : Type} (index : Nat) (items : List α) :
    SingleRootReplayGenerated.pick index items = if index < 2 then items[index]? else none := by
  cases index with
  | zero => cases items <;> rfl
  | succ n =>
    cases n with
    | zero => cases items with
      | nil => rfl
      | cons first rest => cases rest <;> rfl
    | succ n => simp [SingleRootReplayGenerated.pick]; omega

/-- The generated terminal comparator tests actual string equality. -/
public theorem generated_atomGoal_eq (actual expected : String) :
    SingleRootReplayGenerated.atomGoal actual expected = decide (actual = expected) := by
  by_cases equal : actual = expected <;> simp [SingleRootReplayGenerated.atomGoal, equal]

/-- The generated first-order tree implements all replay-control decisions,
including terminal, fuel, invalid step, missing branch, mismatch and continue. -/
public theorem generated_decision_eq (input : ReplayDecision.Inputs) :
    SingleRootReplayGenerated.decision input =
      if input.empty then .terminal
      else if !input.fuelPositive then .fuel
      else if !input.stepValid then .invalidStep
      else if !input.branchFound || !input.eventMatches then .mismatch
      else .continueStep := by
  cases input with
  | mk empty fuelPositive stepValid branchFound eventMatches =>
    cases empty <;> cases fuelPositive <;> cases stepValid <;> cases branchFound <;> cases eventMatches <;>
      rfl

/-- The generated predecessor saturates at zero for every natural number. -/
public theorem generated_decrement_eq (fuel : Nat) :
    SingleRootReplayGenerated.decrement fuel = fuel - 1 := by
  cases fuel <;> rfl

/-- A positive fuel budget decreases by exactly one in the generated code. -/
public theorem generated_decrement_succ (fuel : Nat) :
    SingleRootReplayGenerated.decrement (fuel + 1) = fuel := rfl

/-- Event shapes admitted by `cr.event`: a single root and atom payloads. -/
@[expose] public def eventAllowed : Event → Bool
  | .self 0 => true
  | .send 0 0 (.atom _) => true
  | .handle 0 0 (.atom _) => true
  | .receive 0 (.atom _) => true
  | .exit 0 (.atom _) => true
  | _ => false

@[expose] public def valid (choices : List Choice) : Bool :=
  choices.all fun choice => choice.index < 2 && eventAllowed choice.action

/-- Direct source-shaped replay: validate each portable event and index, check
fuel before taking a step, and require an exact atom result at termination. -/
@[expose] public def check : Nat → LocalState → List Choice → String → Bool
  | _, .stopped _ _ _ (.atom actual), [], goal => SingleRootReplayGenerated.atomGoal actual goal
  | _, _, [], _ => false
  | 0, _, _ :: _, _ => false
  | fuel + 1, state, choice :: rest, goal =>
    if choice.index < 2 && eventAllowed choice.action then
      match SingleRootReplayGenerated.pick choice.index (SingleRootSourceModel.sourceSteps state) with
      | some (actual, next) =>
        if SingleRootReplayGenerated.decision ⟨false, true, true, true, decide (actual = choice.action)⟩ = .continueStep then
          check (SingleRootReplayGenerated.decrement (fuel + 1)) next rest goal else false
      | none => false
    else false

/-- The independently structured portable check agrees with the Lean replay
checker on all states and traces within its declared event/index format. -/
public theorem check_eq (fuel : Nat) (state : LocalState) (choices : List Choice) (goal : String) :
    check fuel state choices goal = (valid choices && accepts fuel state choices (.atom goal)) := by
  induction choices generalizing fuel state with
  | nil =>
    cases state with
    | live env code queue mailbox => simp [check, valid, accepts, replay]
    | stopped env queue mailbox value =>
      cases value with
      | atom name =>
        simp [check, valid, accepts, replay, SingleRootReplayGenerated.atomGoal]
        by_cases h : name = goal <;> simp [h]
      | integer _ => simp [check, valid, accepts, replay]
      | pid _ => simp [check, valid, accepts, replay]
  | cons choice rest ih =>
    cases fuel with
    | zero => simp [check, valid, accepts, replay]
    | succ fuel =>
      by_cases hi : choice.index < 2
      · cases he : eventAllowed choice.action with
        | false => simp [check, valid, accepts, replay, hi, he]
        | true =>
          cases found : (SingleRootSourceModel.sourceSteps state)[choice.index]? with
          | none => simp [check, valid, accepts, replay, generated_pick_eq, hi, he, found]
          | some pair =>
            rcases pair with ⟨actual, next⟩
            by_cases equal : actual = choice.action
            · simpa [check, valid, accepts, replay, generated_pick_eq, generated_decision_eq, SingleRootReplayGenerated.decrement, hi, he, found, equal] using ih fuel next
            · simp [check, valid, accepts, replay, generated_pick_eq, generated_decision_eq, hi, he, found, equal]
      · simp [check, valid, accepts, replay, hi]

/-- A positive portable check proves the same actual Lynx reachability result. -/
public theorem check_reaches (message pattern result : String) (fuel : Nat)
    (choices : List Choice) (goal : String)
    (checked : check fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices goal = true) :
    Lynx.reachable (translated message pattern result) (.ok (.atom goal)) := by
  rw [check_eq] at checked
  simp only [Bool.and_eq_true] at checked
  exact accepts_reaches message pattern result fuel choices (.atom goal) checked.2

end Lynx.Shen.SingleRootPortableReplay
