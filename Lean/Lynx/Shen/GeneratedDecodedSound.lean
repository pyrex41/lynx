module
public import Lynx.Shen.GeneratedClosedSound

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-! The input node is arbitrary; the only node premise is its source decoder result. -/
public theorem decoded_step_reflects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (event : PortableEvent) (portable : index < 2)
    (node : SValue) (more : List SValue) (goal : String)
    (decoded : withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]))
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (node :: more), liveEncoding env code queue mailbox,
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
  have decode : cb "cr.step" [node] = some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using decoded
  have dispatch : cb "crg.steps" [liveEncoding env code queue mailbox] = some (.list steps) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick,
      source_step_preserves_dispatch, source_fields_preserve_dispatch,
      source_dispatch_contract] using dispatchExact
  have route := driver_step_to_selection cb fuel depth (node)
    (liveEncoding env code queue mailbox) (.string goal) (.integer (Int.ofNat index)) (portableEventEncoding event)
    more steps decision decode dispatch
  have pick := source_pick_any (withSourceStep (withSourceFields (withSourceDispatch external))) index steps portable
  change runDriverSource cb (fuel + 20) "cr.replay" _ = _ at success
  have castEq : Int.ofNat (depth + 1) = Int.ofNat depth + 1 := by exact Int.natCast_add depth 1
  rw [castEq] at success
  change runDriverSource cb (fuel + 20) "cr.replay"
    [.list (node :: more), liveEncoding env code queue mailbox,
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
      have unroll := source_driver_step cb fuel depth (node) (liveEncoding env code queue mailbox)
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

public theorem driver_decoded_stopped_rejects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (queue mailbox : List Value) (result : Value)
    (index : Nat) (event : PortableEvent) (portable : index < 2) (node : SValue) (more : List SValue) (goal : String)
    (decoded : withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event])) :
    runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (node :: more),
        stateEncoding (.stopped env queue mailbox result), .string goal, .integer (Int.ofNat (depth + 1))] =
      some (.list [.symbol "rejected", .symbol "transition-mismatch"]) := by
  let cb := sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external)))
  have decision : cb "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step") := by
    simpa [cb, sourceCallbacks] using source_primitives_preserve_decision (withSourcePick (withSourceStep (withSourceFields (withSourceDispatch external))))
  have decode : cb "cr.step" [node] = some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using decoded
  have dispatch : cb "crg.steps" [stateEncoding (.stopped env queue mailbox result)] = some (.list []) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick,
      source_step_preserves_dispatch, source_fields_preserve_dispatch, withSourceDispatch, dispatchFuel, stateEncoding] using
      dispatch_stopped env queue mailbox result
  have route := driver_step_to_selection cb fuel depth (node)
    (stateEncoding (.stopped env queue mailbox result)) (.string goal) (.integer (Int.ofNat index)) (portableEventEncoding event)
    more [] decision decode dispatch
  have pick := source_pick_any (withSourceStep (withSourceFields (withSourceDispatch external))) index [] portable
  have missing : ([] : List SValue)[index]? = none := by cases index <;> rfl
  rw [missing] at pick
  change cb "crg.pick" _ = _ at pick
  rw [pick] at route
  simp only [Option.bind_some] at route
  have reject := driver_selected_missing cb fuel (portableEventEncoding event) (.list more) (.string goal)
    (.integer ((depth : Int) + 1)) (by simpa [cb, boolValue] using
      (source_decision_mismatch (withSourceStep (withSourceFields (withSourceDispatch external))) false false (Or.inl rfl)))
  rw [reject] at route
  have castEq : Int.ofNat (depth + 1) = Int.ofNat depth + 1 := by exact Int.natCast_add depth 1
  rw [castEq]
  change runDriverSource cb (fuel + 20) "cr.replay"
    [.list (node :: more), stateEncoding (.stopped env queue mailbox result),
      .string goal, .integer ((depth : Int) + 1)] = _
  exact route

/-- Every transport object has a source-decoded portable event and index. -/
@[expose] public def DecodedNodes (external : String → List SValue → Option SValue) (nodes : List SValue) : Prop :=
  ∀ node ∈ nodes, ∃ index : Fin 2, ∃ event : PortableEvent,
    withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
      some (.list [.symbol "found", .integer (Int.ofNat index.val), portableEventEncoding event])

/-- Either ordering of the two supported fields is decoded identically. -/
public theorem source_step_reversed (external : String → List SValue → Option SValue)
    (index : Nat) (event : PortableEvent) (portable : index < 2) :
    withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step"
      [fieldObjectEncoding [("event", portableEventTransport event), ("index", portableIndexTransport index)]] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
  apply source_step_contract _ _ index event portable
  · simpa [withSourceFields] using fields_reversed (portableIndexTransport index) (portableEventTransport event)
  · simpa [withSourceFields, fieldLookup, lookupEncoding] using
      get_source_exact "index" [("event", portableEventTransport event), ("index", portableIndexTransport index)] 0
  · simpa [withSourceFields, fieldLookup, lookupEncoding] using
      get_source_exact "event" [("event", portableEventTransport event), ("index", portableIndexTransport index)] 0

/-- Every canonical portable object also satisfies the source-decoded domain. -/
public theorem canonical_trace_decoded (external : String → List SValue → Option SValue)
    (trace : List (Fin 2 × PortableEvent)) : DecodedNodes external (canonicalTrace trace) := by
  intro node member
  obtain ⟨⟨index, event⟩, _, rfl⟩ := List.mem_map.mp member
  refine ⟨index, event, ?_⟩
  exact source_step_contract (withSourceFields (withSourceDispatch external)) _ index.val event index.isLt
    (source_fields_canonical (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))
    (source_get_canonical_index (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))
    (source_get_canonical_event (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))

/-- A successful driver over arbitrary source-decoded transport objects has a
portable typed witness. Its trace choices are recovered from decoder outputs. -/
public theorem decoded_driver_sound (external : String → List SValue → Option SValue)
    (nodes : List SValue) (wellFormed : DecodedNodes external nodes) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay" [.list nodes, stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ trace : List (Fin 2 × PortableEvent), ∃ final,
      trace.length = nodes.length ∧ ClosedObjectWitness goal depth state (canonicalTrace trace) (traceChoices trace) final := by
  induction nodes generalizing depth state with
  | nil =>
    have canonical : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        (12 * ([] : List (Fin 2 × PortableEvent)).length + 20) "cr.replay"
        [.list (canonicalTrace []), stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
        some (.list [.symbol "witness"]) := by simpa [canonicalTrace] using success
    obtain ⟨final, witness⟩ := canonical_driver_sound external [] depth state valid goal canonical
    exact ⟨[], final, rfl, witness⟩
  | cons node rest ih =>
    obtain ⟨index, event, decoded⟩ := wellFormed node (by simp)
    have restValid : DecodedNodes external rest := by
      intro other member
      exact wellFormed other (by simp [member])
    cases depth with
    | zero =>
      have reject := driver_zero_rejects (withSourceStep (withSourceFields (withSourceDispatch external)))
        (12 * (rest.length + 1) + 8) node (stateEncoding state) (.string goal) rest
      simp only [List.length_cons] at success
      have fuelEq : 12 * (rest.length + 1) + 20 = (12 * (rest.length + 1) + 8) + 12 := by omega
      rw [fuelEq] at success
      change runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        (12 * (rest.length + 1) + 8 + 12) "cr.replay" [.list (node :: rest), stateEncoding state,
          .string goal, .integer 0] = _ at success
      rw [reject] at success
      simp at success
    | succ depth =>
      cases state with
      | stopped env queue mailbox result =>
        have reject := driver_decoded_stopped_rejects external (12 * rest.length + 12) depth env queue mailbox result
          index.val event index.isLt node rest goal decoded
        simp only [List.length_cons, Nat.mul_succ] at success
        have fuelEq : 12 * rest.length + 12 + 20 = (12 * rest.length + 12) + 20 := by omega
        rw [fuelEq] at success
        rw [reject] at success
        simp at success
      | live env code queue mailbox =>
        simp only [List.length_cons, Nat.mul_succ] at success
        have fuelEq : 12 * rest.length + 12 + 20 = (12 * rest.length + 12) + 20 := by omega
        rw [fuelEq] at success
        obtain ⟨next, chosen, tail⟩ := decoded_step_reflects external (12 * rest.length + 12) depth env code valid
          queue mailbox index.val event index.isLt node rest goal decoded success
        have member : (portableEventMeaning event, next) ∈ Lynx.Shen.SingleRootSourceModel.sourceSteps (.live env code queue mailbox) := by
          rw [← Lynx.Shen.GeneratedRootReplay.generated_steps_eq (.live env code queue mailbox) valid]
          exact List.mem_of_getElem? chosen
        have fragment := Lynx.Shen.SingleRootSourceModel.sourceStep_fragment (LiteralCode.safe valid env)
          (Lynx.Shen.SingleRootSourceModel.AtomCode.head (LiteralCode.atoms valid))
          queue mailbox (portableEventMeaning event) next member
        have nextValid : LiteralState next := FragmentStep.literal fragment valid
        have tailSuccess : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
            (12 * rest.length + 20) "cr.replay" [.list rest, stateEncoding next,
              .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"]) := by
          rw [driver_source_run]
          simpa [Nat.add_assoc] using tail
        obtain ⟨trace, final, length, witness⟩ := ih restValid depth next nextValid tailSuccess
        refine ⟨(index, event) :: trace, final, ?_, ?_⟩
        · simp [length]
        · exact ClosedObjectWitness.step depth env code queue mailbox valid (canonicalTrace trace) (traceChoices trace)
            index.val event event next final index.isLt rfl chosen witness

private theorem witness_terminal {goal depth state nodes choices final}
    (witness : ClosedObjectWitness goal depth state nodes choices final) :
    ∃ env queue mailbox, final = .stopped env queue mailbox (.atom goal) := by
  induction witness with
  | done _ env queue mailbox => exact ⟨env, queue, mailbox, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Successful source-decoded transports imply a typed replay to the goal. -/
public theorem decoded_driver_replay (external : String → List SValue → Option SValue)
    (nodes : List SValue) (wellFormed : DecodedNodes external nodes) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay" [.list nodes, stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ choices final, sourceReplay depth state choices = some final ∧
      ∃ env queue mailbox, final = .stopped env queue mailbox (.atom goal) := by
  obtain ⟨trace, final, _, witness⟩ := decoded_driver_sound external nodes wellFormed depth state valid goal success
  exact ⟨traceChoices trace, final, witness.sourceReplay, witness_terminal witness⟩

/-- Successful source-decoded transports reach the goal in the established
translated single-root program. -/
public theorem decoded_driver_reaches (external : String → List SValue → Option SValue)
    (message pattern goal : String) (nodes : List SValue) (wellFormed : DecodedNodes external nodes) (depth : Nat)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay" [.list nodes,
        stateEncoding (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
          .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom goal))] [] []),
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern goal) (.ok (.atom goal)) := by
  have valid : LiteralState (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
      .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom goal))] [] []) :=
    .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  obtain ⟨choices, final, replay, env, queue, mailbox, rfl⟩ :=
    decoded_driver_replay external nodes wellFormed depth _ valid goal success
  exact sourceReplay_reaches message pattern goal depth choices env queue mailbox (.atom goal) replay

end Lynx.Shen.GeneratedShenSyntax
