module
public import Lynx.Shen.GeneratedClosedStopped

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- Canonical portable source steps carry only supported indices and events. -/
@[expose] public def canonicalTrace (trace : List (Fin 2 × PortableEvent)) : List SValue :=
  trace.map fun (index, event) => canonicalStepObject index.val event

@[expose] public def traceChoices (trace : List (Fin 2 × PortableEvent)) : List Choice :=
  trace.map fun (index, event) => ⟨index.val, portableEventMeaning event⟩

private theorem empty_stopped_goal (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (queue mailbox : List Value) (result : Value) (goal : String)
    (success : runDriverSource (sourceCallbacks external) (fuel + 20) "cr.replay"
      [.list [], stateEncoding (.stopped env queue mailbox result), .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"])) : result = .atom goal := by
  have decision := source_primitives_preserve_terminal external (decide (Int.ofNat depth > 0))
  have h := driver_replay_empty (sourceCallbacks external) (fuel + 8) depth
    (stateEncoding (.stopped env queue mailbox result)) (.string goal)
    (by simpa [sourceCallbacks] using decision)
  rw [driver_source_run] at success
  simp only [Nat.add_assoc] at h
  have finished : callDriver (sourceCallbacks external) (fuel + 16) "cr.finished"
      [stateEncoding (.stopped env queue mailbox result), .string goal] = some (.list [.symbol "witness"]) := by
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
    · have comparison : sourceCallbacks external "crg.atom-goal" [.string actual, .string goal] = some (.symbol "false") := by
        change runAtomGoalSource actual goal = _
        rw [atomGoal_source_exact]
        simp [boolValue, ne]
      have bad := source_terminal_wrong_goal (sourceCallbacks external) (fuel + 6) (.string actual) (.string goal)
        (.list (envEncoding env)) (.list []) (.list (queueEncoding queue)) (.list (mailboxEncoding mailbox)) comparison
      rw [driver_source_run] at bad
      simp only [Nat.add_assoc] at bad
      change callDriver (sourceCallbacks external) (fuel + 16) "cr.finished"
        [stateEncoding (.stopped env queue mailbox (.atom actual)), .string goal] = _ at bad
      rw [bad] at finished
      simp at finished

/-- A successful canonical modeled driver run constructs a checked typed
witness. No typed chosen-step premises are supplied. -/
public theorem canonical_driver_sound (external : String → List SValue → Option SValue)
    (trace : List (Fin 2 × PortableEvent)) (depth : Nat) (state : LocalState) (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * trace.length + 20) "cr.replay" [.list (canonicalTrace trace), stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ final, ClosedObjectWitness goal depth state (canonicalTrace trace) (traceChoices trace) final := by
  induction trace generalizing depth state with
  | nil =>
    cases state with
    | live env code queue mailbox =>
      have reject := driver_empty_live_rejects
        (withSourceStep (withSourceFields (withSourceDispatch external))) 8 depth env code queue mailbox goal
      simp only [canonicalTrace, List.map_nil, List.length_nil, Nat.mul_zero, Nat.zero_add] at success
      change runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        (8 + 12) "cr.replay" [.list [], liveEncoding env code queue mailbox, .string goal, .integer (Int.ofNat depth)] = _ at success
      rw [reject] at success
      simp at success
    | stopped env queue mailbox result =>
      have resultEq := empty_stopped_goal
        (withSourceStep (withSourceFields (withSourceDispatch external))) 0 depth env queue mailbox result goal
        (by simpa [canonicalTrace] using success)
      subst result
      exact ⟨_, ClosedObjectWitness.done depth env queue mailbox⟩
  | cons item rest ih =>
    rcases item with ⟨index, event⟩
    cases depth with
    | zero =>
      have reject := driver_zero_rejects (withSourceStep (withSourceFields (withSourceDispatch external)))
        (12 * (rest.length + 1) + 8) (canonicalStepObject index.val event) (stateEncoding state) (.string goal) (canonicalTrace rest)
      simp only [canonicalTrace, List.map_cons, List.length_cons] at success
      have fuelEq : 12 * (rest.length + 1) + 20 = (12 * (rest.length + 1) + 8) + 12 := by omega
      rw [fuelEq] at success
      change runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        (12 * (rest.length + 1) + 8 + 12) "cr.replay"
        [.list (canonicalStepObject index.val event :: canonicalTrace rest), stateEncoding state, .string goal, .integer 0] = _ at success
      rw [reject] at success
      simp at success
    | succ depth =>
      cases state with
      | stopped env queue mailbox result =>
        have reject := driver_stopped_nonempty_rejects external (12 * rest.length + 12) depth env queue mailbox result
          index.val event index.isLt (canonicalTrace rest) goal
        simp only [canonicalTrace, List.map_cons, List.length_cons, Nat.mul_succ] at success
        have fuelEq : 12 * rest.length + 12 + 20 = (12 * rest.length + 12) + 20 := by omega
        rw [fuelEq] at success
        change runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
          (12 * rest.length + 12 + 20) "cr.replay"
          [.list (canonicalStepObject index.val event :: canonicalTrace rest), stateEncoding (.stopped env queue mailbox result),
            .string goal, .integer (Int.ofNat (depth + 1))] = _ at success
        rw [reject] at success
        simp at success
      | live env code queue mailbox =>
        simp only [canonicalTrace, List.map_cons, List.length_cons, Nat.mul_succ] at success
        have fuelEq : 12 * rest.length + 12 + 20 = (12 * rest.length + 12) + 20 := by omega
        rw [fuelEq] at success
        obtain ⟨next, chosen, tail⟩ := successful_step_reflects external (12 * rest.length + 12) depth env code valid
          queue mailbox index.val event index.isLt (canonicalTrace rest) goal success
        have member : (portableEventMeaning event, next) ∈ Lynx.Shen.SingleRootSourceModel.sourceSteps (.live env code queue mailbox) := by
          rw [← Lynx.Shen.GeneratedRootReplay.generated_steps_eq (.live env code queue mailbox) valid]
          exact List.mem_of_getElem? chosen
        have fragment := Lynx.Shen.SingleRootSourceModel.sourceStep_fragment (LiteralCode.safe valid env)
          (Lynx.Shen.SingleRootSourceModel.AtomCode.head (LiteralCode.atoms valid))
          queue mailbox (portableEventMeaning event) next member
        have nextValid : LiteralState next := FragmentStep.literal fragment valid
        have tailSuccess : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
            (12 * rest.length + 20) "cr.replay" [.list (canonicalTrace rest), stateEncoding next,
              .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"]) := by
          rw [driver_source_run]
          simpa [Nat.add_assoc] using tail
        obtain ⟨final, witness⟩ := ih depth next nextValid tailSuccess
        refine ⟨final, ?_⟩
        exact ClosedObjectWitness.step depth env code queue mailbox valid (canonicalTrace rest) (traceChoices rest)
          index.val event event next final index.isLt rfl chosen witness

private theorem witness_final {goal depth state nodes choices final}
    (witness : ClosedObjectWitness goal depth state nodes choices final) :
    ∃ env queue mailbox, final = .stopped env queue mailbox (.atom goal) := by
  induction witness with
  | done _ env queue mailbox => exact ⟨env, queue, mailbox, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Successful canonical driver output is a successful typed source replay. -/
public theorem canonical_driver_replay (external : String → List SValue → Option SValue)
    (trace : List (Fin 2 × PortableEvent)) (depth : Nat) (state : LocalState) (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * trace.length + 20) "cr.replay" [.list (canonicalTrace trace), stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ final, sourceReplay depth state (traceChoices trace) = some final ∧
      ∃ env queue mailbox, final = .stopped env queue mailbox (.atom goal) := by
  obtain ⟨final, witness⟩ := canonical_driver_sound external trace depth state valid goal success
  exact ⟨final, witness.sourceReplay, witness_final witness⟩

/-- The established translated root program reaches the requested atom when
the source-linked modeled driver returns a canonical portable witness. -/
public theorem canonical_driver_reaches (external : String → List SValue → Option SValue)
    (message pattern goal : String) (trace : List (Fin 2 × PortableEvent)) (depth : Nat)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * trace.length + 20) "cr.replay" [.list (canonicalTrace trace),
        stateEncoding (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
          .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom goal))] [] []),
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern goal) (.ok (.atom goal)) := by
  have valid : LiteralState (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
      .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom goal))] [] []) :=
    .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  obtain ⟨final, replay, env, queue, mailbox, rfl⟩ := canonical_driver_replay external trace depth _ valid goal success
  exact sourceReplay_reaches message pattern goal depth (traceChoices trace) env queue mailbox (.atom goal) replay

end Lynx.Shen.GeneratedShenSyntax
