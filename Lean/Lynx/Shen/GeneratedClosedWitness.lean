module

public import Lynx.Shen.GeneratedObjectWitness

/-! Close the modeled root-dispatch callback for canonical portable witnesses.
The actual Shen reader/JIT, JSON-byte parsing and executable refinement remain
outside this proof; this module never enables certificate acceptance. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- A live encoded root determines the fuel bound required by the proved
receive interpreter. Unsupported encodings retain a fixed diagnostic bound. -/
@[expose] public def dispatchFuel : SValue → Nat
  | .list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, _, _, _, .list mailbox, .symbol "running"]]] =>
    4 * mailbox.length + 28
  | _ => 28

/-- Install the exact source-linked dispatcher at the external callback seam. -/
@[expose] public def withSourceDispatch (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "crg.steps" then
    match args with
    | [state] => runDispatchSource (modeledCall (dispatchFuel state)) state
    | _ => none
  else external name args

/-- Encoded live states recover exactly the bound used in `composed_steps`. -/
public theorem dispatchFuel_live (env : Env) (code : List Instruction) (queue mailbox : List Value) :
    dispatchFuel (liveEncoding env code queue mailbox) = 4 * mailbox.length + 28 := by
  simp [dispatchFuel, liveEncoding, mailboxEncoding]

/-- The source dispatcher callback contract is automatic on every typed live
state in the proved fragment. -/
public theorem source_dispatch_contract (external : String → List SValue → Option SValue)
    (env : Env) (code : List Instruction) (queue mailbox : List Value) :
    withSourceDispatch external "crg.steps" [liveEncoding env code queue mailbox] =
      runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox) := by
  simp only [withSourceDispatch, ↓reduceIte, dispatchFuel_live]

/-- Canonical typed witnesses no longer assume any field, decoder, helper or
root-dispatch callback. The arbitrary external fallback is never needed on a
successful witness in this fragment. -/
public inductive ClosedObjectWitness (goal : String) :
    Nat → LocalState → List SValue → List Choice → LocalState → Prop where
  | done (depth : Nat) (env : Env) (queue mailbox : List Value) :
      ClosedObjectWitness goal depth (.stopped env queue mailbox (.atom goal)) [] []
        (.stopped env queue mailbox (.atom goal))
  | step (depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value)
      (valid : LiteralCode code) (nodes : List SValue) (choices : List Choice)
      (index : Nat) (actual expected : PortableEvent) (next final : LocalState)
      (portableIndex : index < 2) (equal : actual = expected)
      (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning actual, next))
      (tail : ClosedObjectWitness goal depth next nodes choices final) :
      ClosedObjectWitness goal (depth + 1) (.live env code queue mailbox)
        (canonicalStepObject index expected :: nodes) (⟨index, portableEventMeaning expected⟩ :: choices) final

public theorem ClosedObjectWitness.toObjectWitness (external : String → List SValue → Option SValue)
    {goal depth state nodes choices final}
    (witness : ClosedObjectWitness goal depth state nodes choices final) :
    ObjectWitness (withSourceDispatch external) goal depth state nodes choices final := by
  induction witness with
  | done depth env queue mailbox => exact ObjectWitness.done depth env queue mailbox
  | @step depth env code queue mailbox valid nodes choices index actual expected next final
      portableIndex equal chosen tail ih =>
    apply ObjectWitness.step depth env code queue mailbox valid nodes choices index actual expected next final
      portableIndex equal chosen
    · exact source_dispatch_contract external env code queue mailbox
    · exact ih

public theorem ClosedObjectWitness.driver (external : String → List SValue → Option SValue)
    {goal depth state nodes choices final}
    (witness : ClosedObjectWitness goal depth state nodes choices final) :
    runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay"
      [.list nodes, stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"]) := (witness.toObjectWitness external).driver

public theorem ClosedObjectWitness.sourceReplay {goal depth state nodes choices final}
    (witness : ClosedObjectWitness goal depth state nodes choices final) :
    sourceReplay depth state choices = some final := (witness.toObjectWitness (fun _ _ => none)).sourceReplay

public theorem ClosedObjectWitness.reaches
    (message pattern result : String) (depth : Nat) (nodes : List SValue) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (witness : ClosedObjectWitness result depth
      (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
      nodes choices (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  exact ObjectWitness.reaches (withSourceDispatch (fun _ _ => none)) message pattern result depth nodes choices
    env queue mailbox value (witness.toObjectWitness (fun _ _ => none))

end Lynx.Shen.GeneratedShenSyntax
