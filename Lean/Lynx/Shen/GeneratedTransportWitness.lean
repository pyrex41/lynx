module

public import Lynx.Shen.GeneratedStepProof

/-! Portable typed step transports are decoded by the exact source-linked step
model. Object-field callbacks and source-dispatch agreement remain assumptions;
JSON byte parsing and Shen/JIT execution remain outside this theorem. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

public inductive TransportWitness (external : String → List SValue → Option SValue) (goal : String) :
    Nat → LocalState → List SValue → List Choice → LocalState → Prop where
  | done (depth : Nat) (env : Env) (queue mailbox : List Value) :
      TransportWitness external goal depth (.stopped env queue mailbox (.atom goal)) [] []
        (.stopped env queue mailbox (.atom goal))
  | step (depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value)
      (valid : LiteralCode code) (node : SValue) (nodes : List SValue) (choices : List Choice)
      (index : Nat) (actual expected : PortableEvent) (next final : LocalState)
      (portableIndex : index < 2) (equal : actual = expected)
      (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning actual, next))
      (fields : external "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "true"))
      (getIndex : external "sd.get" [node, .string "index"] = some (portableIndexTransport index))
      (getEvent : external "sd.get" [node, .string "event"] = some (portableEventTransport expected))
      (dispatch : external "crg.steps" [liveEncoding env code queue mailbox] =
        runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox))
      (tail : TransportWitness external goal depth next nodes choices final) :
      TransportWitness external goal (depth + 1) (.live env code queue mailbox) (node :: nodes)
        (⟨index, portableEventMeaning expected⟩ :: choices) final

/-- The source-linked decoder discharges `cr.step`; the remaining external
contracts are exactly field validation/lookup and dispatcher agreement. -/
public theorem TransportWitness.toDecodedWitness {external goal depth state nodes choices final}
    (witness : TransportWitness external goal depth state nodes choices final) :
    DecodedWitness (withSourceStep external) goal depth state nodes choices final := by
  induction witness with
  | done depth env queue mailbox => exact DecodedWitness.done depth env queue mailbox
  | @step depth env code queue mailbox valid node nodes choices index actual expected next final
      portableIndex equal chosen fields getIndex getEvent dispatch tail ih =>
    apply DecodedWitness.step depth env code queue mailbox valid node nodes choices index actual expected next final
      portableIndex equal chosen
    · exact source_step_contract external node index expected portableIndex fields getIndex getEvent
    · simpa [source_step_preserves_dispatch] using dispatch
    · exact ih

public theorem TransportWitness.driver {external goal depth state nodes choices final}
    (witness : TransportWitness external goal depth state nodes choices final) :
    runDriverSource (sourceCallbacks (withSourceStep external)) (12 * nodes.length + 20) "cr.replay"
      [.list nodes, stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"]) := witness.toDecodedWitness.driver

public theorem TransportWitness.sourceReplay {external goal depth state nodes choices final}
    (witness : TransportWitness external goal depth state nodes choices final) :
    sourceReplay depth state choices = some final := witness.toDecodedWitness.sourceReplay

public theorem TransportWitness.reaches (external : String → List SValue → Option SValue)
    (message pattern result : String) (depth : Nat) (nodes : List SValue) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (witness : TransportWitness external result depth
      (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
      nodes choices (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  exact DecodedWitness.reaches (withSourceStep external) message pattern result depth nodes choices
    env queue mailbox value witness.toDecodedWitness

end Lynx.Shen.GeneratedShenSyntax
