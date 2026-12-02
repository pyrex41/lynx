module

public import Lynx.Shen.GeneratedClosedWitness

/-! Reverse correspondence for the source-linked model. This does not prove
Shen/JIT execution or JSON-byte parsing and does not enable admission. -/
namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- A selected encoded position came from a typed branch at the same index. -/
public theorem encodeMany_get_inv (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) (values : List SValue)
    (index : Nat) (encoded : SValue)
    (h : encodeMany code branches = some values) (selected : values[index]? = some encoded) :
    ∃ branch, branches[index]? = some branch ∧ encodeOne code branch = some encoded := by
  induction branches generalizing values index with
  | nil =>
    simp [encodeMany] at h
    simp [h] at selected
  | cons head rest ih =>
    have h' : (do
        let value ← encodeOne code head
        let remaining ← encodeMany code rest
        pure (value :: remaining)) = some values := by
      simpa [encodeMany] using h
    cases hv : encodeOne code head with
    | none => simp [hv] at h'
    | some value =>
      cases hr : encodeMany code rest with
      | none => simp [hv, hr] at h'
      | some remaining =>
        simp [hv, hr] at h'
        subst values
        cases index with
        | zero =>
          simp at selected
          subst encoded
          exact ⟨head, rfl, hv⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at selected ⊢
          exact ih remaining index hr selected

/-- A chosen source-dispatch output reflects a typed root-program choice at
the same index; no typed choice is supplied as a premise. -/
public theorem dispatch_choice_reflects (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (values : List SValue) (encoded : SValue)
    (dispatch : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list values))
    (selected : values[index]? = some encoded) :
    ∃ branch, (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? = some branch ∧
      encodeOne codeEncoding branch = some encoded := by
  have h := composed_steps env code valid queue mailbox
  rw [dispatch] at h
  cases hv : encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) with
  | none => simp [hv] at h
  | some encodedValues =>
    simp [hv] at h
    subst values
    exact encodeMany_get_inv codeEncoding _ encodedValues index encoded hv selected

/-- An encoded portable event identifies both the typed event and next state. -/
public theorem encodeOne_portable_inv (branch : Event × LocalState) (event : PortableEvent)
    (nextEncoded : SValue)
    (h : encodeOne codeEncoding branch = some (.list [.symbol "transition", portableEventEncoding event, nextEncoded])) :
    ∃ next, branch = (portableEventMeaning event, next) ∧ stateEncoding next = nextEncoded := by
  rcases branch with ⟨actual, next⟩
  cases actual <;> cases next <;> cases event <;>
    simp_all [encodeOne, branchEncoding, portableEventMeaning, portableEventEncoding,
      stateEncoding, liveEncoding, valueEncoding]
  all_goals cases ‹Value› <;> simp_all
  all_goals cases ‹Value› <;> simp_all

/-- A source-selected portable transition determines the typed transition and
its complete successor state. -/
public theorem dispatch_portable_reflects (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (values : List SValue)
    (event : PortableEvent) (nextEncoded : SValue)
    (dispatch : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list values))
    (selected : values[index]? = some (.list [.symbol "transition", portableEventEncoding event, nextEncoded])) :
    ∃ next, (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
      some (portableEventMeaning event, next) ∧ stateEncoding next = nextEncoded := by
  obtain ⟨branch, chosen, encoded⟩ := dispatch_choice_reflects env code valid queue mailbox index values _ dispatch selected
  obtain ⟨next, rfl, nextEq⟩ := encodeOne_portable_inv branch event nextEncoded encoded
  exact ⟨next, chosen, nextEq⟩

/-- A nonempty trace cannot produce a witness when its replay budget is zero. -/
public theorem driver_zero_rejects (external : String → List SValue → Option SValue)
    (fuel : Nat) (step state goal : SValue) (more : List SValue) :
    runDriverSource (sourceCallbacks external) (fuel + 12) "cr.replay"
      [.list (step :: more), state, goal, .integer 0] =
      some (.list [.symbol "rejected", .symbol "fuel"]) := by
  have decision : sourceCallbacks external "crg.decision"
      [.symbol "false", .symbol "false", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "fuel") := by
    have d (f : String → List SValue → Option SValue) :
        withSourceDecision f "crg.decision"
          [.symbol "false", .symbol "false", .symbol "true", .symbol "true", .symbol "true"] =
          some (.symbol "fuel") := by
      unfold withSourceDecision
      rw [ite_eq_left rfl]
      simp only [decodeDriverBool, Bind.bind, Option.bind]
      rw [decision_source_exact]
      rfl
    simpa [sourceCallbacks, withSourcePrimitives] using d (withSourcePick external)
  have h := source_replay_route (sourceCallbacks external) (fuel + 2) (.list (step :: more)) state goal 0
  simp only [driverEquals, boolValue, Bool.false_eq_true, ↓reduceIte] at h
  simp only [show ¬ (0 : Int) > 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at h
  rw [driver_source_run] at h
  simp only [Nat.add_assoc] at h
  change _ = (callDriver (sourceCallbacks external) (fuel + 9) "crg.decision" _).bind _ at h
  change callDriver (sourceCallbacks external) (fuel + 9) "crg.decision"
    [.symbol "false", .symbol "false", .symbol "true", .symbol "true", .symbol "true"] = _ at decision
  rw [decision] at h
  simp only [Option.bind_some] at h
  rw [driver_source_run] at ⊢
  rw [h]
  have reject := source_fuel_rejected (sourceCallbacks external) (fuel + 6) step state goal (.integer 0) more
  rw [driver_source_run] at reject
  simpa [Nat.add_assoc] using reject

/-- An exhausted trace cannot finish while the root is still live. -/
public theorem driver_empty_live_rejects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value) (goal : String) :
    runDriverSource (sourceCallbacks external) (fuel + 12) "cr.replay"
      [.list [], liveEncoding env code queue mailbox, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) := by
  rw [driver_source_run]
  have decision := source_primitives_preserve_terminal external (decide (Int.ofNat depth > 0))
  have h := driver_replay_empty (sourceCallbacks external) fuel depth (liveEncoding env code queue mailbox)
    (.string goal) (by simpa [sourceCallbacks] using decision)
  have finished : callDriver (sourceCallbacks external) (fuel + 8) "cr.finished"
      [liveEncoding env code queue mailbox, .string goal] =
      some (.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) := by rfl
  rw [finished] at h
  simpa using h

/-- A terminal witness must report the requested atom. -/
public theorem driver_empty_stopped_goal (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (queue mailbox : List Value) (result : Value) (goal : String)
    (success : runDriverSource (sourceCallbacks external) (fuel + 22) "cr.replay"
      [.list [], stateEncoding (.stopped env queue mailbox result), .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"])) : result = .atom goal := by
  have decision := source_primitives_preserve_terminal external (decide (Int.ofNat depth > 0))
  have h := driver_replay_empty (sourceCallbacks external) (fuel + 10) depth
    (stateEncoding (.stopped env queue mailbox result)) (.string goal)
    (by simpa [sourceCallbacks] using decision)
  rw [driver_source_run] at success
  simp only [Nat.add_assoc] at h
  have finished : callDriver (sourceCallbacks external) (fuel + 18) "cr.finished"
      [stateEncoding (.stopped env queue mailbox result), .string goal] =
      some (.list [.symbol "witness"]) := by
    rw [← h]
    simpa [Nat.add_assoc] using success
  cases result with
  | integer n =>
    change some (SValue.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) = _ at finished
    simp at finished
  | pid n =>
    change some (SValue.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) = _ at finished
    simp at finished
  | atom actual =>
    by_cases ne : actual = goal
    · subst actual; rfl
    ·
      have comparison : sourceCallbacks external "crg.atom-goal" [.string actual, .string goal] = some (.symbol "false") := by
        change runAtomGoalSource actual goal = _
        rw [atomGoal_source_exact]
        simp [boolValue, ne]
      have bad := source_terminal_wrong_goal (sourceCallbacks external) (fuel + 8) (.string actual) (.string goal)
        (.list (envEncoding env)) (.list []) (.list (queueEncoding queue)) (.list (mailboxEncoding mailbox)) comparison
      rw [driver_source_run] at bad
      simp only [Nat.add_assoc] at bad
      change callDriver (sourceCallbacks external) (fuel + 18) "cr.finished"
        [stateEncoding (.stopped env queue mailbox (.atom actual)), .string goal] = _ at bad
      rw [bad] at finished
      simp at finished

end Lynx.Shen.GeneratedShenSyntax
