module
public import Lynx.Shen.GeneratedClosedDecision

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation

/-- A stopped root supplies no transitions in the source dispatcher. -/
public theorem dispatch_stopped (env : Env) (queue mailbox : List Value) (result : Value) :
    runDispatchSource (modeledCall 28) (stateEncoding (.stopped env queue mailbox result)) = some (.list []) := by
  apply dispatch_correct _ _ [] [] [] [] []
  · simp only [modeledCall, String.reduceEq, ↓reduceIte, source_self]
    simp [stateEncoding, run, selfRule, matchPattern, matchList, matchPrefix, bind, lookup]
  · simp only [modeledCall, String.reduceEq, ↓reduceIte, source_send]
    simp [stateEncoding, run, sendRule, matchPattern, matchList, matchPrefix, bind, lookup]
  · simp only [modeledCall, String.reduceEq, ↓reduceIte]
    rw [runReceiveSource, select_source_tokens, keep_source_tokens, received_source_tokens, receive_source_tokens]
    rfl
  · simp only [modeledCall, String.reduceEq, ↓reduceIte, source_return]
    simp [stateEncoding, run, returnRule, matchPattern, matchList, matchPrefix, bind, lookup]
  · simp only [modeledCall, String.reduceEq, ↓reduceIte, source_handle]
    cases queue <;> simp [stateEncoding, queueEncoding, run, handleRule, matchPattern, matchList, matchPrefix, bind, lookup]

/-- A canonical nonempty trace cannot produce a witness after root termination. -/
public theorem driver_stopped_nonempty_rejects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (queue mailbox : List Value) (result : Value)
    (index : Nat) (event : PortableEvent) (portable : index < 2) (more : List SValue) (goal : String) :
    runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (canonicalStepObject index event :: more),
        stateEncoding (.stopped env queue mailbox result), .string goal, .integer (Int.ofNat (depth + 1))] =
      some (.list [.symbol "rejected", .symbol "transition-mismatch"]) := by
  let cb := sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external)))
  have decision : cb "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step") := by
    simpa [cb, sourceCallbacks] using source_primitives_preserve_decision (withSourcePick (withSourceStep (withSourceFields (withSourceDispatch external))))
  have decode : cb "cr.step" [canonicalStepObject index event] = some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
    have h := source_step_contract (withSourceFields (withSourceDispatch external)) (canonicalStepObject index event) index event portable
      (source_fields_canonical (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
      (source_get_canonical_index (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
      (source_get_canonical_event (withSourceDispatch external) (portableIndexTransport index) (portableEventTransport event))
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using h
  have dispatch : cb "crg.steps" [stateEncoding (.stopped env queue mailbox result)] = some (.list []) := by
    simpa [cb, sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick,
      source_step_preserves_dispatch, source_fields_preserve_dispatch, withSourceDispatch, dispatchFuel, stateEncoding] using
      dispatch_stopped env queue mailbox result
  have route := driver_step_to_selection cb fuel depth (canonicalStepObject index event)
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
    [.list (canonicalStepObject index event :: more), stateEncoding (.stopped env queue mailbox result),
      .string goal, .integer ((depth : Int) + 1)] = _
  exact route

end Lynx.Shen.GeneratedShenSyntax
