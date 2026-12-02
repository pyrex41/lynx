module

public import Lynx.Term

/-! A bounded, abstract reference explorer for the experimental Shen machine.

The inputs `finished` and `steps` are parameters. This file proves enumeration
for these inputs; it does not establish that Shen computes them, that any Core
adapter preserves meaning, or that they refine `Lynx.Concurrent.Step`. -/

namespace Lynx.Shen.ConcurrentReference

/-- An enabled machine branch is either a transition or an unsupported step. -/
public inductive Branch (State Event Reason : Type) where
  | step (event : Event) (state : State)
  | unsupported (reason : Reason)
  deriving Repr, DecidableEq

/-- The four different ways exploration can stop. Trace order is chronological. -/
public inductive Outcome (State Event Reason : Type) where
  | terminal (state : State) (trace : List Event)
  | deadlock (state : State) (trace : List Event)
  | cutoff (state : State) (trace : List Event)
  | blocked (reason : Reason) (trace : List Event)
  deriving Repr, DecidableEq

/-- The oracle is deliberately abstract: its correctness is a separate obligation. -/
public structure Machine (State Event Reason : Type) where
  finished : State → Bool
  steps : State → List (Branch State Event Reason)

/-- Enumerate every branch, retaining duplicates and the full trace. -/
@[expose] public def explore (m : Machine State Event Reason) : Nat → State → List Event →
    List (Outcome State Event Reason)
  | fuel, state, trace =>
    if m.finished state then [.terminal state trace.reverse]
    else match m.steps state with
      | [] => [.deadlock state trace.reverse]
      | branches@(_ :: _) =>
        match fuel with
        | 0 => [.cutoff state trace.reverse]
        | fuel + 1 => branches.flatMap fun branch =>
          match branch with
          | .step event next => explore m fuel next (event :: trace)
          | .unsupported reason => [.blocked reason trace.reverse]

/-- A declarative derivation mirrors the four leaf conditions and each enabled
branch. The budget decreases only for an actual transition. -/
public inductive Derives (m : Machine State Event Reason) : Nat → State → List Event →
    Outcome State Event Reason → Prop where
  | terminal (fuel state trace) : m.finished state = true →
      Derives m fuel state trace (.terminal state trace.reverse)
  | deadlock (fuel state trace) : m.finished state = false → m.steps state = [] →
      Derives m fuel state trace (.deadlock state trace.reverse)
  | cutoff (state trace) : m.finished state = false → m.steps state ≠ [] →
      Derives m 0 state trace (.cutoff state trace.reverse)
  | blocked (fuel state trace reason) : m.finished state = false →
      Branch.unsupported reason ∈ m.steps state →
      Derives m (fuel + 1) state trace (.blocked reason trace.reverse)
  | step (fuel state trace event next outcome) : m.finished state = false →
      Branch.step event next ∈ m.steps state →
      Derives m fuel next (event :: trace) outcome →
      Derives m (fuel + 1) state trace outcome

/-- The list returned by the reference explorer is exactly the bounded
transition derivation, including cutoff and unsupported leaves. -/
public theorem explore_iff_derives (m : Machine State Event Reason) (fuel : Nat)
    (state : State) (trace : List Event) (outcome : Outcome State Event Reason) :
    outcome ∈ explore m fuel state trace ↔ Derives m fuel state trace outcome := by
  induction fuel generalizing state trace outcome with
  | zero =>
    by_cases done : m.finished state = true
    · simp only [explore, done, ↓reduceIte, List.mem_singleton]
      constructor
      · intro h; cases h; exact .terminal 0 state trace done
      · intro h; cases h with
        | terminal => rfl
        | deadlock _ _ _ notDone => simp [done] at notDone
        | cutoff _ _ notDone => simp [done] at notDone
    · have notDone : m.finished state = false := Bool.eq_false_iff.mpr done
      by_cases empty : m.steps state = []
      · simp only [explore, notDone, Bool.false_eq_true, ↓reduceIte, empty, List.mem_singleton]
        constructor
        · intro h; cases h; exact .deadlock 0 state trace notDone empty
        · intro h; cases h with
          | terminal _ _ _ yes => simp [notDone] at yes
          | deadlock => rfl
          | cutoff _ _ _ nonempty => exact False.elim (nonempty empty)
      · cases hs : m.steps state with
        | nil => contradiction
        | cons first rest =>
          simp only [explore, notDone, Bool.false_eq_true, ↓reduceIte, hs, List.mem_singleton]
          constructor
          · intro h; cases h; exact .cutoff state trace notDone empty
          · intro h; cases h with
            | terminal _ _ _ yes => simp [notDone] at yes
            | deadlock _ _ _ _ noSteps => simp [hs] at noSteps
            | cutoff => rfl
  | succ fuel ih =>
    by_cases done : m.finished state = true
    · simp only [explore, done, ↓reduceIte, List.mem_singleton]
      constructor
      · intro h; cases h; exact .terminal (fuel + 1) state trace done
      · intro h; cases h with
        | terminal => rfl
        | deadlock _ _ _ notDone => simp [done] at notDone
        | blocked _ _ _ _ notDone => simp [done] at notDone
        | step _ _ _ _ _ _ notDone => simp [done] at notDone
    · have notDone : m.finished state = false := Bool.eq_false_iff.mpr done
      cases hs : m.steps state with
      | nil =>
        simp only [explore, notDone, Bool.false_eq_true, ↓reduceIte, hs, List.mem_singleton]
        constructor
        · intro h; cases h; exact .deadlock (fuel + 1) state trace notDone hs
        · intro h; cases h with
          | terminal _ _ _ yes => simp [notDone] at yes
          | deadlock => rfl
          | blocked _ _ _ _ _ member => simp [hs] at member
          | step _ _ _ _ _ _ _ member => simp [hs] at member
      | cons first rest =>
        rw [explore]
        simp only [notDone, Bool.false_eq_true, ↓reduceIte, hs, List.mem_flatMap]
        constructor
        · rintro ⟨branch, member, derived⟩
          cases branch with
          | step event next =>
            exact .step fuel state trace event next outcome notDone (by simpa [hs] using member)
              ((ih next (event :: trace) outcome).mp derived)
          | unsupported reason =>
            simp only [List.mem_singleton] at derived
            cases derived
            exact .blocked fuel state trace reason notDone (by simpa [hs] using member)
        · intro proof
          cases proof with
          | terminal _ _ _ yes => simp [notDone] at yes
          | deadlock _ _ _ _ noSteps => simp [hs] at noSteps
          | blocked _ _ _ reason _ member =>
            exact ⟨.unsupported reason, by simpa [hs] using member, by simp⟩
          | step _ _ _ event next _ _ member nextProof =>
            exact ⟨.step event next, by simpa [hs] using member,
              (ih next (event :: trace) outcome).mpr nextProof⟩

end Lynx.Shen.ConcurrentReference
