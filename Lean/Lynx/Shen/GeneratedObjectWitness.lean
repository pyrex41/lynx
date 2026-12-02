module

public import Lynx.Shen.GeneratedFieldCanonical
public import Lynx.Shen.GeneratedFieldKeysProof

/-! Compose source-linked field helpers with already-decoded canonical step
objects. JSON-byte parsing, Shen/JIT semantics, and dispatcher callback
agreement remain explicit boundaries; no executable admission is enabled. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- The canonical two-field object shape of a portable typed step. -/
@[expose] public def canonicalStepObject (index : Nat) (event : PortableEvent) : SValue :=
  fieldObjectEncoding [("index", portableIndexTransport index), ("event", portableEventTransport event)]

/-- This witness has no step-decoder or field-helper assumptions. It retains
only source-dispatch agreement as an external callback contract. -/
public inductive ObjectWitness (external : String → List SValue → Option SValue) (goal : String) :
    Nat → LocalState → List SValue → List Choice → LocalState → Prop where
  | done (depth : Nat) (env : Env) (queue mailbox : List Value) :
      ObjectWitness external goal depth (.stopped env queue mailbox (.atom goal)) [] []
        (.stopped env queue mailbox (.atom goal))
  | step (depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value)
      (valid : LiteralCode code) (nodes : List SValue) (choices : List Choice)
      (index : Nat) (actual expected : PortableEvent) (next final : LocalState)
      (portableIndex : index < 2) (equal : actual = expected)
      (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning actual, next))
      (dispatch : external "crg.steps" [liveEncoding env code queue mailbox] =
        runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox))
      (tail : ObjectWitness external goal depth next nodes choices final) :
      ObjectWitness external goal (depth + 1) (.live env code queue mailbox)
        (canonicalStepObject index expected :: nodes) (⟨index, portableEventMeaning expected⟩ :: choices) final

/-- Source-linked field helpers discharge every field validation and lookup
contract in a canonical portable witness. -/
public theorem ObjectWitness.toTransportWitness {external goal depth state nodes choices final}
    (witness : ObjectWitness external goal depth state nodes choices final) :
    TransportWitness (withSourceFields external) goal depth state nodes choices final := by
  induction witness with
  | done depth env queue mailbox => exact TransportWitness.done depth env queue mailbox
  | @step depth env code queue mailbox valid nodes choices index actual expected next final
      portableIndex equal chosen dispatch tail ih =>
    apply TransportWitness.step depth env code queue mailbox valid (canonicalStepObject index expected)
      nodes choices index actual expected next final portableIndex equal chosen
    · exact source_fields_canonical external (portableIndexTransport index) (portableEventTransport expected)
    · exact source_get_canonical_index external (portableIndexTransport index) (portableEventTransport expected)
    · exact source_get_canonical_event external (portableIndexTransport index) (portableEventTransport expected)
    · simpa [source_fields_preserve_dispatch] using dispatch
    · exact ih

public theorem ObjectWitness.driver {external goal depth state nodes choices final}
    (witness : ObjectWitness external goal depth state nodes choices final) :
    runDriverSource (sourceCallbacks (withSourceStep (withSourceFields external)))
      (12 * nodes.length + 20) "cr.replay"
      [.list nodes, stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"]) := witness.toTransportWitness.driver

public theorem ObjectWitness.sourceReplay {external goal depth state nodes choices final}
    (witness : ObjectWitness external goal depth state nodes choices final) :
    sourceReplay depth state choices = some final := witness.toTransportWitness.sourceReplay

public theorem ObjectWitness.reaches (external : String → List SValue → Option SValue)
    (message pattern result : String) (depth : Nat) (nodes : List SValue) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (witness : ObjectWitness external result depth
      (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
      nodes choices (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  exact TransportWitness.reaches (withSourceFields external) message pattern result depth nodes choices
    env queue mailbox value witness.toTransportWitness

end Lynx.Shen.GeneratedShenSyntax
