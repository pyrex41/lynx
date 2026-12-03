module
public import Lynx.Shen.ShenReplayDriverCoverage

/-! Bind the driver's original ordered objects to the typed replay choices.
This is a theorem about the source model, not execution of the Shen reader. -/
namespace Lynx.Shen.ReplayTransport
open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.SingleRootReplay
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.GeneratedRootReplay

/-- Object field order is immaterial, but each index and event is retained. -/
@[expose] public def orderedChoices (trace : List OrderedStep) : List Choice :=
  trace.map fun step => ⟨step.2.1.val, portableEventMeaning step.2.2⟩

/-- An exact source trace replays with precisely its original choices. -/
public theorem indexed_trace_replays {state final : LocalState} {trace : List OrderedStep}
    (path : IndexedTrace state trace final) (valid : LiteralState state) :
    Lynx.Shen.GeneratedRootReplay.replay trace.length state (orderedChoices trace) = some final := by
  induction path with
  | nil state => rfl
  | cons state next final step rest chosen tail ih =>
    have nextValid : LiteralState next := by
      cases state with
      | live env code queue mailbox =>
        exact selected_literal env code valid queue mailbox step.2.1.val step.2.2 next chosen
      | stopped env queue mailbox result =>
        simp [Lynx.Shen.SingleRootSourceModel.sourceSteps,
          Lynx.Shen.SingleRootSourceModel.sourceOwn,
          Lynx.Shen.SingleRootSourceModel.sourceHandle] at chosen
    simp only [orderedChoices, List.map_cons, List.length_cons,
      Lynx.Shen.GeneratedRootReplay.replay, generated_steps_eq state valid, chosen]
    simpa [orderedChoices] using ih nextValid

/-- A successful modeled driver binds all original indices and typed events to
one replay ending at the requested atom. -/
public theorem driver_binds_typed_replay (external : String → List SValue → Option SValue)
    (trace : List OrderedStep) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * (traceNodes trace).length + 20) "cr.replay" [.list (traceNodes trace),
        stateEncoding state, .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ env queue mailbox,
      Lynx.Shen.GeneratedRootReplay.replay trace.length state (orderedChoices trace) =
        some (.stopped env queue mailbox (.atom goal)) := by
  obtain ⟨env, queue, mailbox, path⟩ := trace_driver_exact_goal external trace depth state valid goal success
  exact ⟨env, queue, mailbox, indexed_trace_replays path valid⟩
end Lynx.Shen.ReplayTransport
