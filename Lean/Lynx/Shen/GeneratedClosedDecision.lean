module
public import Lynx.Shen.GeneratedClosedReverse

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- The source decision callback rejects either missing choices or bad events. -/
public theorem source_decision_mismatch (external : String → List SValue → Option SValue)
    (found eventMatches : Bool) (bad : found = false ∨ eventMatches = false) :
    sourceCallbacks external "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", boolValue found, boolValue eventMatches] =
      some (.symbol "mismatch") := by
  cases found <;> cases eventMatches <;> simp only [boolValue] at *
  case true.true => simp at bad
  all_goals
    unfold sourceCallbacks withSourcePrimitives withSourceDecision
    simp only [Bool.false_eq_true, ↓reduceIte, String.reduceEq, decodeDriverBool, Bind.bind, Option.bind]
    rw [decision_source_exact]
    rfl

/-- The source pick callback reports the selected index or the missing marker. -/
public theorem source_pick_any (external : String → List SValue → Option SValue)
    (index : Nat) (values : List SValue) (portable : index < 2) :
    sourceCallbacks external "crg.pick" [.integer (Int.ofNat index), .list values] =
      some (match values[index]? with
        | none => .symbol "missing"
        | some value => .list [.symbol "found", value]) := by
  cases index with
  | zero =>
    simp only [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick, String.reduceEq, ↓reduceIte]
    change runPickSource 0 values = _
    rw [pick_source_exact, Lynx.Shen.SingleRootPortableReplay.generated_pick_eq]
    cases values <;> rfl
  | succ index =>
    cases index with
    | zero =>
      simp only [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick, String.reduceEq, ↓reduceIte, Nat.reduceAdd]
      change runPickSource 1 values = _
      rw [pick_source_exact, Lynx.Shen.SingleRootPortableReplay.generated_pick_eq]
      cases values with
      | nil => rfl
      | cons first rest => cases rest <;> rfl
    | succ index => omega

/-- A successful canonical driver step identifies its typed successor, with
no chosen-step premise. The recursive witness remains to be inverted. -/
public theorem successful_step_reflects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (event : PortableEvent) (portable : index < 2)
    (more : List SValue) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (canonicalStepObject index event :: more), liveEncoding env code queue mailbox,
        .string goal, .integer (Int.ofNat (depth + 1))] = some (.list [.symbol "witness"])) :
    ∃ next, (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning event, next) ∧
      callDriver (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external)))) (fuel + 8)
        "cr.replay" [.list more, stateEncoding next, .string goal, .integer (Int.ofNat depth)] =
        some (.list [.symbol "witness"]) := by
  let cb := sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external)))
  obtain ⟨steps, hsteps⟩ := encoded_steps_exists env code valid queue mailbox
  have dispatchExact : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list steps) := by
    rw [← composed_steps env code valid queue mailbox, hsteps]
    rfl
  have decision : cb "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step") := by
    simpa [cb, sourceCallbacks] using source_primitives_preserve_decision (withSourcePick (withSourceStep (withSourceFields (withSourceDispatch external))))
  have decode : cb "cr.step" [canonicalStepObject index event] = some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
    have h := source_step_contract (withSourceFields (withSourceDispatch external)) (canonicalStepObject index event) index event portable
      (source_fields_canonical (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
      (source_get_canonical_index (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
      (source_get_canonical_event (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using h
  have dispatch : cb "crg.steps" [liveEncoding env code queue mailbox] = some (.list steps) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick,
      source_step_preserves_dispatch, source_fields_preserve_dispatch,
      source_dispatch_contract] using dispatchExact
  have route := driver_step_to_selection cb fuel depth (canonicalStepObject index event)
    (liveEncoding env code queue mailbox) (.string goal) (.integer (Int.ofNat index)) (portableEventEncoding event)
    more steps decision decode dispatch
  have pick := source_pick_any (withSourceStep (withSourceFields (withSourceDispatch external))) index steps portable
  change runDriverSource cb (fuel + 20) "cr.replay" _ = _ at success
  have castEq : Int.ofNat (depth + 1) = Int.ofNat depth + 1 := by exact Int.natCast_add depth 1
  rw [castEq] at success
  change runDriverSource cb (fuel + 20) "cr.replay"
    [.list (canonicalStepObject index event :: more), liveEncoding env code queue mailbox,
      .string goal, .integer ((depth : Int) + 1)] = _ at success
  change cb "crg.pick" _ = _ at pick
  cases chosen : steps[index]? with
  | none =>
    rw [chosen] at pick
    rw [route, pick] at success
    have reject := driver_selected_missing cb fuel (portableEventEncoding event) (.list more) (.string goal)
      (.integer ((depth : Int) + 1)) (by simpa [cb, boolValue] using
        (source_decision_mismatch (withSourceStep (withSourceFields (withSourceDispatch external))) false false (Or.inl rfl)))
    simp only [Option.bind_some] at success
    rw [reject] at success
    simp at success
  | some selected =>
    rw [chosen] at pick
    obtain ⟨branch, typed, encoded⟩ := dispatch_choice_reflects env code valid queue mailbox index steps selected dispatchExact chosen
    obtain ⟨actual, nextEncoded, shape⟩ := encodeOne_transition_shape branch selected encoded
    subst selected
    by_cases equal : samePortableEvent actual (portableEventEncoding event) = true
    · have eventEq := portable_comparison_reflects actual (portableEventEncoding event) equal
      subst actual
      obtain ⟨next, branchEq, nextEq⟩ := encodeOne_portable_inv branch event nextEncoded encoded
      subst branch
      subst nextEncoded
      refine ⟨next, typed, ?_⟩
      have decrement : cb "crg.decrement" [.integer (Int.ofNat (depth + 1))] = some (.integer (Int.ofNat depth)) := by
        exact source_decrement_contract _ depth
      have unroll := source_driver_step cb fuel depth (canonicalStepObject index event) (liveEncoding env code queue mailbox)
        (.string goal) (.integer (Int.ofNat index)) (stateEncoding next) more steps event event rfl decision decode dispatch
        (by simpa [cb, pick, chosen] using pick) decrement
      rw [unroll] at success
      exact success
    · have mismatch : samePortableEvent actual (portableEventEncoding event) = false := by cases h : samePortableEvent actual (portableEventEncoding event) <;> simp_all
      have reject := driver_selected_mismatch cb fuel actual (portableEventEncoding event) nextEncoded (.list more) (.string goal)
        (.integer ((depth : Int) + 1)) mismatch (by simpa [cb, boolValue] using
          (source_decision_mismatch (withSourceStep (withSourceFields (withSourceDispatch external))) true false (Or.inr rfl)))
      rw [route, pick] at success
      simp only [Option.bind_some] at success
      rw [reject] at success
      simp at success

end Lynx.Shen.GeneratedShenSyntax
