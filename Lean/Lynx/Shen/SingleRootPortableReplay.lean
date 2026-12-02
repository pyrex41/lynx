module

public import Lynx.Shen.SingleRootReplay

/-! A source-shaped Lean transcription of the restricted portable Shen replay.
The correspondence below is kernel checked between Lean definitions. It is not
an interpretation or proof of the separate Shen source or JSON transport. -/
namespace Lynx.Shen.SingleRootPortableReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReplay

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
  | _, .stopped _ _ _ (.atom actual), [], goal => actual == goal
  | _, _, [], _ => false
  | 0, _, _ :: _, _ => false
  | fuel + 1, state, choice :: rest, goal =>
    if choice.index < 2 && eventAllowed choice.action then
      match (SingleRootSourceModel.sourceSteps state)[choice.index]? with
      | some (actual, next) => if actual = choice.action then check fuel next rest goal else false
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
        simp [check, valid, accepts, replay]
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
          | none => simp [check, valid, accepts, replay, hi, he, found]
          | some pair =>
            rcases pair with ⟨actual, next⟩
            by_cases equal : actual = choice.action
            · simpa [check, valid, accepts, replay, hi, he, found, equal] using ih fuel next
            · simp [check, valid, accepts, replay, hi, he, found, equal]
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
