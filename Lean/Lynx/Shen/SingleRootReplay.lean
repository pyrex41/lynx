module

public import Lynx.Shen.SingleRootReaches

/-! Bounded replay of source-model choices. This proves the Lean source-shaped
model, not the semantics of executing the separate Shen replay implementation. -/
namespace Lynx.Shen.SingleRootReplay

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSafety
open Lynx.Shen.SingleRootSourceModel Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootReaches

/-- A portable step records both the zero-based branch index and the expected
event. A mismatch or an out-of-range branch is rejected. -/
public structure Choice where
  index : Nat
  action : ConcurrentMachine.Event
  deriving Repr

/-- Consume at most `fuel` transition choices. Empty traces are allowed at zero
fuel; the caller must separately require a stopped successful final state. -/
@[expose] public def replay : Nat → LocalState → List Choice → Option LocalState
  | _, state, [] => some state
  | 0, _, _ :: _ => none
  | fuel + 1, state, choice :: rest => do
    let (actual, next) ← (sourceSteps state)[choice.index]?
    if actual = choice.action then replay fuel next rest else none

/-- Successful replay is a real run of the source-shaped scheduler with exactly
the claimed event trace. This does not depend on fuel being sufficient a priori. -/
public theorem replay_run {fuel state choices final}
    (checked : replay fuel state choices = some final) :
    SourceRun state (choices.map Choice.action) final := by
  induction choices generalizing fuel state with
  | nil =>
    simp [replay] at checked
    subst final
    exact .refl _
  | cons choice rest ih =>
    cases fuel with
    | zero => simp [replay] at checked
    | succ fuel =>
      simp only [replay] at checked
      cases found : (sourceSteps state)[choice.index]? with
      | none => simp [found] at checked
      | some pair =>
        rcases pair with ⟨actual, next⟩
        simp [found] at checked
        obtain ⟨equal, tailChecked⟩ := checked
        have member : (choice.action, next) ∈ sourceSteps state := by
          rw [← equal]
          exact List.mem_of_getElem? found
        exact .step member (ih tailChecked)

/-- A successful replay ending in a stopped state gives a real terminal run of
the generated Result, provided the input is the verified closed fragment. -/
public theorem replay_reaches (message pattern result : String) (fuel : Nat) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (checked : replay fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices = some (.stopped env queue mailbox value)) :
    Lynx.reachable (translated message pattern result) (.ok (term value)) := by
  have source := replay_run checked
  have safe : SafeState (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) := by
    apply Safe.self
    apply Safe.send
    apply Safe.receive
    intro selected
    exact Safe.returnValue _ _ _ rfl
  have atoms : AtomState (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) :=
    .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  have fragment := sourceRun_fragment source safe atoms
  obtain ⟨_, _, actual, terminal⟩ := fragment_terminal_source message pattern result fragment
  exact Lynx.reachable_of_run (translated message pattern result) actual terminal

/-- A replay is a witness only if it ends in a stopped state with the exact
requested value. -/
@[expose] public def accepts (fuel : Nat) (initial : LocalState) (choices : List Choice) (goal : Value) : Bool :=
  match replay fuel initial choices with
  | some (.stopped _ _ _ value) => decide (value = goal)
  | _ => false

/-- A positive replay result proves reachability of the exact goal, rather
than merely asserting that some transition was possible. -/
public theorem accepts_reaches (message pattern result : String) (fuel : Nat)
    (choices : List Choice) (goal : Value)
    (checked : accepts fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices goal = true) :
    Lynx.reachable (translated message pattern result) (.ok (term goal)) := by
  unfold accepts at checked
  cases replayed : replay fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices with
  | none => simp [replayed] at checked
  | some final =>
    cases final with
    | live env code queue mailbox => simp [replayed] at checked
    | stopped env queue mailbox value =>
      simp [replayed] at checked
      subst value
      exact replay_reaches message pattern result fuel choices env queue mailbox goal replayed

end Lynx.Shen.SingleRootReplay

