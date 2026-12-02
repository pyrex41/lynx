module

public import Lynx.Shen.SingleRootReplay
public import Lynx.Shen.SingleRootReplayGenerated
public import Lynx.Shen.RootStepSpec

/-! Replay through the generated first-order root rule program. The Lean
interpreter is related to the established source model below; the semantics of
executing the separately generated Shen source is still an audit boundary. -/
namespace Lynx.Shen.GeneratedRootReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSafety
open Lynx.Shen.SingleRootSourceModel Lynx.Shen.SingleRootReplay
open Lynx.Shen.RootStepSpec

@[expose] public def LiteralState : LocalState → Prop
  | .live _ code _ _ => LiteralCode code
  | .stopped .. => True

public theorem LiteralCode.safe {code} (valid : LiteralCode code) : ∀ env, Safe env code := by
  induction valid with
  | returnValue result => intro env; exact .returnValue _ _ _ rfl
  | self name rest _ ih => intro env; exact .self _ _ _ (ih _)
  | send name message rest _ ih => intro env; exact .send _ _ _ _ (ih _)
  | receive name pattern rest _ ih => intro env; exact .receive _ _ _ _ (fun _ => ih _)

public theorem LiteralCode.atoms {code} (valid : LiteralCode code) : AtomCode code := by
  induction valid with
  | returnValue result => exact .returnValue _
  | self name rest _ ih => exact .self _ _ ih
  | send name message rest _ ih => exact .send _ _ _ ih
  | receive name pattern rest _ ih => exact .receive _ _ _ ih

public theorem FragmentStep.literal {first last action} (step : FragmentStep first action last)
    (valid : LiteralState first) : LiteralState last := by
  cases step with
  | self => cases valid with | self _ _ tail => exact tail
  | send => cases valid with | send _ _ _ tail => exact tail
  | receive => cases valid with | receive _ _ _ tail => exact tail
  | handle => exact valid
  | returnValue => trivial

/-- Generated rule ordering is the proved canonical order. -/
public theorem generated_steps_eq (state : LocalState) (valid : LiteralState state) :
    RootStepSpec.run SingleRootReplayGenerated.rootRules state = sourceSteps state := by
  cases state with
  | live env code queue mailbox => exact canonical_eq env code valid queue mailbox
  | stopped env queue mailbox value => exact canonical_stopped env queue mailbox value

/-- Replay the generated rule interpreter with the same index/event format. -/
@[expose] public def replay : Nat → LocalState → List Choice → Option LocalState
  | _, state, [] => some state
  | 0, _, _ :: _ => none
  | fuel + 1, state, choice :: rest => do
    let (actual, next) ← (RootStepSpec.run SingleRootReplayGenerated.rootRules state)[choice.index]?
    if actual = choice.action then replay fuel next rest else none

/-- Generated-rule replay and the source-model replay agree for every fuel and
trace on the decoded program grammar, preserving its invariant recursively. -/
public theorem replay_eq (fuel : Nat) (state : LocalState) (valid : LiteralState state) (choices : List Choice) :
    replay fuel state choices = SingleRootReplay.replay fuel state choices := by
  induction choices generalizing fuel state with
  | nil => cases fuel <;> rfl
  | cons choice rest ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [replay, SingleRootReplay.replay, generated_steps_eq state valid]
      cases found : (sourceSteps state)[choice.index]? with
      | none => simp
      | some pair =>
        rcases pair with ⟨actual, next⟩
        simp
        by_cases equal : actual = choice.action
        · have member : (actual, next) ∈ sourceSteps state := List.mem_of_getElem? found
          have nextValid : LiteralState next := by
            cases state with
            | stopped env queue mailbox value => simp [sourceSteps, sourceOwn, sourceHandle] at member
            | live env code queue mailbox =>
              have safe := LiteralCode.safe valid env
              have fragment := sourceStep_fragment safe (AtomCode.head (LiteralCode.atoms valid))
                queue mailbox actual next member
              exact FragmentStep.literal fragment valid
          simp [equal, ih fuel next nextValid]
        · simp [equal]

/-- A terminal generated-rule replay witnesses actual reachability for the
closed translated fragment. The Shen implementation is not used in the proof. -/
public theorem replay_reaches (message pattern result : String) (fuel : Nat) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (checked : replay fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices = some (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result) (.ok (term value)) := by
  have valid : LiteralState (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) :=
    .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  rw [replay_eq fuel _ valid choices] at checked
  exact SingleRootReplay.replay_reaches message pattern result fuel choices env queue mailbox value checked

end Lynx.Shen.GeneratedRootReplay

