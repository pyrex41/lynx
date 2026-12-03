module
public import Lynx.Shen.ReplayTransportTrace

/-! Exact mixed-order driver coverage, preserving original indices and events. -/
namespace Lynx.Shen.ReplayTransport
open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.SingleRootReplay
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec Lynx.Shen.GeneratedRootReplay

public inductive IndexedTrace : LocalState → List OrderedStep → LocalState → Prop where
  | nil (state) : IndexedTrace state [] state
  | cons (state next final step rest) :
      (Lynx.Shen.SingleRootSourceModel.sourceSteps state)[step.2.1.val]? =
        some (portableEventMeaning step.2.2, next) →
      IndexedTrace next rest final → IndexedTrace state (step :: rest) final

/-- A selected transition preserves the invariant required to recurse. -/
public theorem selected_literal (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Lynx.Shen.ConcurrentMachine.Value) (index : Nat)
    (event : PortableEvent) (next : LocalState)
    (chosen : (Lynx.Shen.SingleRootSourceModel.sourceSteps (.live env code queue mailbox))[index]? =
      some (portableEventMeaning event, next)) : LiteralState next := by
  have member := List.mem_of_getElem? chosen
  have fragment := Lynx.Shen.SingleRootSourceModel.sourceStep_fragment (LiteralCode.safe valid env)
    (Lynx.Shen.SingleRootSourceModel.AtomCode.head (LiteralCode.atoms valid))
    queue mailbox (portableEventMeaning event) next member
  exact FragmentStep.literal fragment valid

/-- Successful execution follows each original indexed and labelled source
transition, and the final empty replay also succeeds. -/
public theorem trace_driver_exact (external : String → List SValue → Option SValue)
    (trace : List OrderedStep) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * (traceNodes trace).length + 20) "cr.replay" [.list (traceNodes trace),
        stateEncoding state, .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ final remaining, IndexedTrace state trace final ∧ LiteralState final ∧
      runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        20 "cr.replay" [.list [], stateEncoding final, .string goal, .integer (Int.ofNat remaining)] =
        some (.list [.symbol "witness"]) := by
  induction trace generalizing depth state with
  | nil => exact ⟨state, depth, .nil state, valid, by simpa [traceNodes] using success⟩
  | cons step rest ih =>
    cases depth with
    | zero =>
      have reject := driver_zero_rejects (withSourceStep (withSourceFields (withSourceDispatch external)))
        (12 * ((traceNodes rest).length + 1) + 8) (orderedStepNode step) (stateEncoding state) (.string goal) (traceNodes rest)
      simp only [traceNodes, List.map_cons, List.length_cons] at success
      have fuelEq : 12 * (rest.length + 1) + 20 = (12 * (rest.length + 1) + 8) + 12 := by omega
      simp only [traceNodes, List.length_map] at reject
      simp only [List.length_map] at success
      change runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
        (12 * (rest.length + 1) + 20) "cr.replay"
        [.list (orderedStepNode step :: rest.map orderedStepNode), stateEncoding state,
          .string goal, .integer 0] = _ at success
      rw [fuelEq, reject] at success
      simp at success
    | succ depth =>
      cases state with
      | stopped env queue mailbox result =>
        have decoded := trace_nodes_decoded external (step :: rest) (orderedStepNode step) (by simp [traceNodes])
        obtain ⟨index, event, hdecode⟩ := decoded
        have reject := driver_decoded_stopped_rejects external (12 * rest.length + 12) depth env queue mailbox result
          index.val event index.isLt (orderedStepNode step) (traceNodes rest) goal hdecode
        simp only [traceNodes, List.map_cons, List.length_cons, List.length_map, Nat.mul_succ] at success
        simp only [traceNodes] at reject
        rw [reject] at success
        simp at success
      | live env code queue mailbox =>
        obtain ⟨next, chosen, tail⟩ := trace_driver_first_step external step rest depth env code valid queue mailbox goal success
        have nextValid := selected_literal env code valid queue mailbox step.2.1.val step.2.2 next chosen
        obtain ⟨final, remaining, path, finalValid, finished⟩ := ih depth next nextValid tail
        exact ⟨final, remaining, .cons _ _ _ _ _ chosen path, finalValid, finished⟩

/-- The exact trace ends at the requested goal, not merely at some state on
which an empty driver invocation succeeds. -/
public theorem trace_driver_exact_goal (external : String → List SValue → Option SValue)
    (trace : List OrderedStep) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * (traceNodes trace).length + 20) "cr.replay" [.list (traceNodes trace),
        stateEncoding state, .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ env queue mailbox, IndexedTrace state trace (.stopped env queue mailbox (.atom goal)) := by
  obtain ⟨final, remaining, path, finalValid, finished⟩ :=
    trace_driver_exact external trace depth state valid goal success
  have emptySuccess : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * ([] : List (Fin 2 × PortableEvent)).length + 20) "cr.replay"
      [.list (canonicalTrace []), stateEncoding final, .string goal, .integer (Int.ofNat remaining)] =
      some (.list [.symbol "witness"]) := by simpa [canonicalTrace] using finished
  obtain ⟨last, witness⟩ := canonical_driver_sound external [] remaining final finalValid goal emptySuccess
  have replay := witness.sourceReplay
  simp [traceChoices, sourceReplay] at replay
  subst last
  simp only [canonicalTrace, traceChoices, List.map_nil] at witness
  cases witness with
  | done _ env queue mailbox => exact ⟨env, queue, mailbox, path⟩
end Lynx.Shen.ReplayTransport
