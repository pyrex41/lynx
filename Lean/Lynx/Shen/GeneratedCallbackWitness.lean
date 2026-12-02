module

public import Lynx.Shen.GeneratedPrimitiveSource

/-! Compose the four source-linked helper models with the driver witness.
Only step decoding and the external root-dispatch callback remain contracts.
This is not a Shen/JIT or JSON-byte refinement and does not enable admission. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

@[expose] public def sourceCallbacks (external : String → List SValue → Option SValue) :
    String → List SValue → Option SValue :=
  withSourcePrimitives (withSourceDecision (withSourcePick external))

/-- A typed finite witness with only the undecoded-step and root-dispatch
interfaces assumed. Helper callbacks are supplied by source-linked models. -/
public inductive DecodedWitness (external : String → List SValue → Option SValue) (goal : String) :
    Nat → LocalState → List SValue → List Choice → LocalState → Prop where
  | done (depth : Nat) (env : Env) (queue mailbox : List Value) :
      DecodedWitness external goal depth (.stopped env queue mailbox (.atom goal)) [] []
        (.stopped env queue mailbox (.atom goal))
  | step (depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value)
      (valid : LiteralCode code) (raw : SValue) (raws : List SValue) (choices : List Choice)
      (index : Nat) (actual expected : PortableEvent) (next final : LocalState)
      (portableIndex : index < 2) (equal : actual = expected)
      (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning actual, next))
      (decode : external "cr.step" [raw] =
        some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding expected]))
      (dispatch : external "crg.steps" [liveEncoding env code queue mailbox] =
        runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox))
      (tail : DecodedWitness external goal depth next raws choices final) :
      DecodedWitness external goal (depth + 1) (.live env code queue mailbox) (raw :: raws)
        (⟨index, portableEventMeaning expected⟩ :: choices) final

/-- The linked pick, decision, decrement and atom-goal models discharge their
respective contracts throughout the typed driver witness. -/
public theorem DecodedWitness.toDriverWitness {external goal depth state raws choices final}
    (witness : DecodedWitness external goal depth state raws choices final) :
    DriverWitness (sourceCallbacks external) goal depth state raws choices final := by
  induction witness with
  | done depth env queue mailbox =>
    apply DriverWitness.done
    · simpa [sourceCallbacks] using source_primitives_preserve_terminal external (decide (Int.ofNat depth > 0))
    · exact source_atomGoal_contract _ goal
  | @step depth env code queue mailbox valid raw raws choices index actual expected next final
      portableIndex equal chosen decode dispatch tail ih =>
    obtain ⟨steps, hsteps⟩ := encoded_steps_exists env code valid queue mailbox
    have dispatchExact : runDispatchSource (modeledCall (4 * mailbox.length + 28))
        (liveEncoding env code queue mailbox) = some (.list steps) := by
      rw [← composed_steps env code valid queue mailbox, hsteps]
      rfl
    have selected := selected_state_encoding env code valid queue mailbox index actual next steps chosen dispatchExact
    have pickContract : sourceCallbacks external "crg.pick" [.integer (Int.ofNat index), .list steps] =
        (steps[index]?).map (fun value => .list [.symbol "found", value]) := by
      simpa [sourceCallbacks] using source_primitives_preserve_pick external index steps
        (.list [.symbol "transition", portableEventEncoding actual, stateEncoding next]) portableIndex selected
    apply DriverWitness.step depth env code queue mailbox valid raw raws choices index actual expected next final steps
      portableIndex equal chosen
    · simpa [sourceCallbacks] using source_primitives_preserve_decision (withSourcePick external)
    · simpa [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using decode
    · simpa [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick, dispatch] using dispatchExact
    · exact dispatchExact
    · exact pickContract
    · exact source_decrement_contract _ depth
    · exact ih

/-- Whole-trace source-driver success follows once the two remaining callback
interfaces satisfy the explicit witness contracts. -/
public theorem DecodedWitness.driver {external goal depth state raws choices final}
    (witness : DecodedWitness external goal depth state raws choices final) :
    runDriverSource (sourceCallbacks external) (12 * raws.length + 20) "cr.replay"
      [.list raws, stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"]) := witness.toDriverWitness.driver

public theorem DecodedWitness.sourceReplay {external goal depth state raws choices final}
    (witness : DecodedWitness external goal depth state raws choices final) :
    sourceReplay depth state choices = some final := witness.toDriverWitness.sourceReplay

/-- A decoded witness for the established closed translated fixture reaches
the same terminal value in the actual Lynx concurrent model. -/
public theorem DecodedWitness.reaches (external : String → List SValue → Option SValue)
    (message pattern result : String) (depth : Nat) (raws : List SValue) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (witness : DecodedWitness external result depth
      (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
      raws choices (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  exact sourceReplay_reaches message pattern result depth choices env queue mailbox value witness.sourceReplay

end Lynx.Shen.GeneratedShenSyntax
