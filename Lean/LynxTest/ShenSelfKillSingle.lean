module

public import LynxTest.ShenSelfKillComplete
import Lynx.Runner.Elab
meta import Lean
meta import LynxTest.ShenSelfKillComplete
meta import LynxTest.ShenSelfKillBinding
meta import LynxTest.ProofAudit

/-! Isolated selector for the freshly translated original single law. The
fixture parser/reifier and native comparator are not kernel-verified. -/
@[expose] public section
namespace LynxTest.ShenSelfKillSingle

open Lynx
open Lynx.Shen.ReplayTransport
open LynxTest.ShenSelfKillComplete
open LynxTest.ShenSelfKillReconstruct

meta section
open Lean Elab Term

elab "singleSelfKillTransport" : term => do
  let text := include_str "../../Shen/tests/fixtures/self_kill_single_request.json"
  match Lean.Json.parse text with
  | .error error => throwError "single-law capture did not parse: {error}"
  | .ok json =>
      pure (LynxTest.ShenSelfKillComplete.reifyJson
        (LynxTest.ShenSelfKillBinding.normalize json))
end

/-- Exact normalized transport of the pinned fresh request. -/
def snapshot : Value := singleSelfKillTransport

def singleEntry : Entry :=
  ⟨"Elixir.SelfKillProofsTest", "-self_kill/0-fun-0-", 0, 1, false⟩

def singleTable : Term.FunTable := [compileEntry singleEntry]

theorem proof_payload :
    project snapshot [.key "files", .index 2, .key "contents", .index 0,
      .key "proof", .key "source"] = some (.text "(self-kill-all-runs 2 64)") := by rfl

theorem single_closure :
    project snapshot (entryPath 0) = some (closureEntry "-self_kill/0-fun-0-") := by rfl

theorem no_second_closure : project snapshot (entryPath 1) = none := by rfl

/-- All three fresh source definitions agree structurally with the modeled
source from which the existing syntax reconstruction was built. -/
theorem fresh_parent_core :
    project snapshot [.key "files", .index 0, .key "contents", .index 0] =
      project LynxTest.ShenSelfKillComplete.snapshot
        [.key "files", .index 0, .key "contents", .index 0] := by rfl

theorem fresh_child_core :
    project snapshot [.key "files", .index 0, .key "contents", .index 1] =
      project LynxTest.ShenSelfKillComplete.snapshot
        [.key "files", .index 0, .key "contents", .index 1] := by rfl

theorem fresh_expectation_core :
    project snapshot [.key "files", .index 0, .key "contents", .index 2] =
      project LynxTest.ShenSelfKillComplete.snapshot
        [.key "files", .index 0, .key "contents", .index 4] := by rfl

/-- Kernel-evaluated all-runs check for the fresh one-entry table, not the
earlier two-entry table. -/
theorem single_checked :
    Lynx.Concurrent.Checked (Lynx.Outcome.isTrue ·.outcome) 64
      (Lynx.apply (fun dispatch => denote dispatch expectation) singleTable 2) := by
  lynx_kernel

theorem single_all_runs :
    Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch expectation) singleTable 2)
      (.ok (.atom "true")) := by
  exact Lynx.concurrent_of_check
    (Lynx.apply (fun dispatch => denote dispatch expectation) singleTable 2)
    Lynx.Outcome.isTrue 64 single_checked fun _ => Lynx.Outcome.eq_of_isTrue

structure Certificate where
  moduleName : String
  lawName : String
  arity : Nat
  proofTag : String
  depth : Nat
  fuel : Nat
  deriving DecidableEq

def expectedCertificates : List Certificate :=
  [⟨"Elixir.SelfKillProofsTest.laws", "self_kill_is_final", 0, "self-kill-all-runs", 2, 64⟩]

/-- Exact-shape candidate selection. No caller supplies the snapshot. -/
def candidate {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (field : String) (certificates : List Certificate) :
    Option (Code Term × Term.FunTable) :=
  if input = encode bytes snapshot ∧ field = "ensures" ∧
      certificates = expectedCertificates then
    some (expectation, singleTable)
  else none

theorem candidate_sound {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (field : String) (certificates : List Certificate) (code : Code Term)
    (table : Term.FunTable) (accepted : candidate bytes input field certificates = some (code, table)) :
    input = encode bytes snapshot ∧ field = "ensures" ∧
      certificates = expectedCertificates ∧
      Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch code) table 2)
        (.ok (.atom "true")) := by
  unfold candidate at accepted
  split at accepted
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at accepted
    rcases accepted with ⟨rfl, rfl⟩
    exact ⟨h.1, h.2.1, h.2.2, single_all_runs⟩
  · contradiction

theorem candidate_complete {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes) :
    candidate bytes (encode bytes snapshot) "ensures" expectedCertificates =
      some (expectation, singleTable) := by
  simp [candidate]

theorem changed_wire_rejected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (field : String) (certificates : List Certificate)
    (changed : input ≠ encode bytes snapshot) :
    candidate bytes input field certificates = none := by
  simp [candidate, changed]

theorem witness_mode_rejected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (certificates : List Certificate) :
    candidate bytes input "reaches" certificates = none := by
  simp [candidate]

end LynxTest.ShenSelfKillSingle

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillSingle
