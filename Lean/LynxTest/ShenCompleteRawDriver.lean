module

import all LynxTest.ShenStepClassification
public meta import LynxTest.ProofAudit

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- Every node in a successful raw replay is decoded as a portable step. -/
theorem raw_success_decoded_nodes
    (external : String → List SValue → Option SValue)
    (nodes : List SValue) (depth : Nat) (state : LocalState)
    (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay" [.list nodes, stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    DecodedNodes external nodes := by
  induction nodes generalizing depth state with
  | nil => simp [DecodedNodes]
  | cons node rest ih =>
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
      simp only [List.length_cons, Nat.mul_succ] at success
      obtain ⟨index, event, decoded⟩ := raw_success_decoder_found external
        (12 * rest.length + 12) depth node (stateEncoding state) (.string goal) rest (by
          simpa [Int.natCast_add] using success)
      have restDecoded : DecodedNodes external rest := by
        cases state with
        | stopped env queue mailbox result =>
          have reject := driver_decoded_stopped_rejects external (12 * rest.length + 12) depth env queue mailbox result
            index.val event index.isLt node rest goal decoded
          rw [reject] at success
          simp at success
        | live env code queue mailbox =>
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
          exact ih depth next nextValid tailSuccess
      intro other member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨index, event, decoded⟩
      · exact restDecoded other member

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``raw_success_decoded_nodes

end Lynx.Shen.GeneratedShenSyntax
