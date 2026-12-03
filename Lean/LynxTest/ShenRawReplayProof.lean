module

import Lynx.Shen.SourceStepInversion
import Lynx.Shen.GeneratedInvalidDriver
import Lynx.Shen.GeneratedDecodedSound
public meta import LynxTest.ProofAudit

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- A successful nonempty replay can neither block while decoding its first
    raw node nor decode it as invalid. -/
theorem raw_success_decoder_not_blocked_or_invalid
    (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (node :: more), state, goal, .integer ((depth : Int) + 1)] =
        some (.list [.symbol "witness"])) :
    withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] ≠ none ∧
    withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] ≠ some (.symbol "invalid") := by
  let base := withSourceStep (withSourceFields (withSourceDispatch external))
  constructor
  · intro blocked
    have decode : sourceCallbacks base "cr.step" [node] = none := by
      simpa [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using blocked
    have decision : sourceCallbacks base "crg.decision"
        [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
        some (.symbol "continue-step") := by
      simpa [sourceCallbacks] using source_primitives_preserve_decision (withSourcePick base)
    have result := driver_blocked_decoder (sourceCallbacks base) fuel depth node state goal more decode decision
    rw [result] at success
    cases success
  · intro invalid
    exact source_driver_invalid_not_witness base fuel depth node state goal more invalid success

/-- A raw source step that returns `found`, and whose driver succeeds, selects
    precisely the decoded portable event at the decoded branch index. -/
theorem raw_step_reflects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (node i e : SValue) (more : List SValue) (goal : String)
    (decoded : withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
      some (.list [.symbol "found", i, e]))
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (node :: more), liveEncoding env code queue mailbox,
        .string goal, .integer (Int.ofNat (depth + 1))] = some (.list [.symbol "witness"])) :
    ∃ (index : Fin 2) (event : PortableEvent) (next : LocalState),
      i = .integer (Int.ofNat index.val) ∧ e = portableEventEncoding event ∧
      (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index.val]? =
        some (portableEventMeaning event, next) ∧
      callDriver (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external)))) (fuel + 8)
        "cr.replay" [.list more, stateEncoding next, .string goal, .integer (Int.ofNat depth)] =
        some (.list [.symbol "witness"]) := by
  obtain ⟨index, event, rfl, rfl⟩ := source_step_inverts _ node i e decoded
  obtain ⟨next, chosen, tail⟩ := decoded_step_reflects external fuel depth env code valid
    queue mailbox index.val event index.isLt node more goal decoded success
  exact ⟨index, event, next, rfl, rfl, chosen, tail⟩

/-- Found results for arbitrary raw nodes suffice for the exact portable
    witness; neither a canonical input encoding nor event assumptions are needed. -/
theorem raw_found_driver_sound (external : String → List SValue → Option SValue)
    (nodes : List SValue)
    (found : ∀ node ∈ nodes, ∃ i e,
      withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
        some (.list [.symbol "found", i, e]))
    (depth : Nat) (state : LocalState) (valid : LiteralState state) (goal : String)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (12 * nodes.length + 20) "cr.replay" [.list nodes, stateEncoding state,
        .string goal, .integer (Int.ofNat depth)] = some (.list [.symbol "witness"])) :
    ∃ trace : List (Fin 2 × PortableEvent), ∃ final,
      trace.length = nodes.length ∧ ClosedObjectWitness goal depth state (canonicalTrace trace) (traceChoices trace) final := by
  apply decoded_driver_sound external nodes _ depth state valid goal success
  intro node member
  obtain ⟨i, e, decoded⟩ := found node member
  obtain ⟨index, event, rfl, rfl⟩ := source_step_inverts _ node i e decoded
  exact ⟨index, event, decoded⟩

/- Audit obligation: derive `found` above from successful replay itself, for
   each node actually visited. `source_driver_invalid_not_witness` rules out
   invalid and `driver_blocked_decoder` rules out a blocked decoder, but the
   missing first step is a classification of every other possible successful
   `withSourceStep` result as either invalid or a `found` triple. Until then
   `raw_found_driver_sound` explicitly retains this premise. -/

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``raw_success_decoder_not_blocked_or_invalid
  LynxTest.ProofAudit.checkDeclaration ``raw_step_reflects
  LynxTest.ProofAudit.checkDeclaration ``raw_found_driver_sound

end Lynx.Shen.GeneratedShenSyntax
