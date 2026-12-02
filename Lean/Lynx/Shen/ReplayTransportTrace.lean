module
public import Lynx.Shen.ReplayTransportDriver
public import Lynx.Shen.GeneratedDecodedSound

/-! Lift the Lean tagged transport to mixed-order portable trace objects.
This starts with a typed trace, not JSON text or a Shen reader execution. -/
namespace Lynx.Shen.ReplayTransport
open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.SingleRootReplay

/-- The Boolean selects reversed key order. -/
public abbrev OrderedStep := Bool × Fin 2 × PortableEvent

@[expose] public def orderedStepValue (step : OrderedStep) : Value :=
  if step.1 then stepValueReversed (indexLexeme step.2.1.val) step.2.2
  else stepValue (indexLexeme step.2.1.val) step.2.2

@[expose] public def orderedStepNode (step : OrderedStep) : SValue :=
  if step.1 then fieldObjectEncoding [("event", portableEventTransport step.2.2),
    ("index", portableIndexTransport step.2.1.val)]
  else canonicalStepObject step.2.1.val step.2.2

@[expose] public def traceItems : List OrderedStep → Items
  | [] => .nil
  | step :: rest => .cons (orderedStepValue step) (traceItems rest)

@[expose] public def traceValue (trace : List OrderedStep) : Value := .array (traceItems trace)
@[expose] public def traceNodes (trace : List OrderedStep) : List SValue := trace.map orderedStepNode

public theorem ordered_step_to_source (step : OrderedStep) :
    toSValue (expected (orderedStepValue step)) = some (orderedStepNode step) := by
  rcases step with ⟨order, index, event⟩
  cases order with
  | false => exact step_to_source index.val event index.isLt
  | true => exact reversed_step_to_source index.val event index.isLt

public theorem trace_items_to_source (trace : List OrderedStep) :
    toSValues (expectedItems (traceItems trace)) = some (traceNodes trace) := by
  induction trace with
  | nil => rfl
  | cons step rest ih =>
    simp [traceItems, expectedItems, toSValues, traceNodes, ordered_step_to_source, ih]

public theorem trace_value_items_to_source (trace : List OrderedStep) :
    toSValue (expectedItems (traceItems trace)) = some (.list (traceNodes trace)) := by
  cases trace with
  | nil => rfl
  | cons step rest =>
    simp [traceItems, expectedItems, toSValue, traceNodes, ordered_step_to_source,
      trace_items_to_source]

/-- The JSON array wrapper is retained around the decoded node list. -/
public theorem trace_to_source (trace : List OrderedStep) :
    toSValue (decode String.fromUTF8Lossy (encode String.toByteArray (traceValue trace))) =
      some (.list [.symbol "ja", .list (traceNodes trace)]) := by
  rw [utf8_decode_encode]
  simp [traceValue, expected, toSValue, toSValues, trace_value_items_to_source]
/-- Every mixed-order node lies in the source decoder's supported domain. -/
public theorem trace_nodes_decoded (external : String → List SValue → Option SValue)
    (trace : List OrderedStep) : DecodedNodes external (traceNodes trace) := by
  intro node member
  change node ∈ trace.map orderedStepNode at member
  obtain ⟨⟨order, index, event⟩, _, rfl⟩ := List.mem_map.mp member
  refine ⟨index, event, ?_⟩
  cases order with
  | true => exact source_step_reversed external index.val event index.isLt
  | false =>
    exact source_step_contract (withSourceFields (withSourceDispatch external)) _ index.val event index.isLt
      (source_fields_canonical (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))
      (source_get_canonical_index (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))
      (source_get_canonical_event (withSourceDispatch external) (portableIndexTransport index.val) (portableEventTransport event))
/-- If the modeled driver succeeds on the decoded nodes, the translated root
program reaches its goal. Actual Shen and JSON-reader agreement are external. -/
public theorem trace_driver_reaches (external : String → List SValue → Option SValue)
    (message pattern goal : String) (trace : List OrderedStep) (depth : Nat)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * (traceNodes trace).length + 20) "cr.replay" [.list (traceNodes trace),
        stateEncoding (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
          .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom goal))] [] []),
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern goal) (.ok (.atom goal)) :=
  decoded_driver_reaches external message pattern goal (traceNodes trace)
    (trace_nodes_decoded external trace) depth success
end Lynx.Shen.ReplayTransport
