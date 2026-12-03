module

public import LynxTest.ShenSelfKillComplete
meta import LynxTest.ProofAudit

/-! A candidate-only model of a possible checker-dispatch branch. This does not
produce `verified`, does not implement the native checker, and does not cover
the other three laws in the captured request. -/
@[expose] public section
namespace LynxTest.ShenSelfKillCandidate

open Lynx.Shen.ReplayTransport
open LynxTest.ShenSelfKillComplete
open LynxTest.ShenSelfKillReconstruct

inductive ProofKind where
  | selfKillAllRuns
  | witness
  | other

structure Certificate where
  moduleName : String
  lawName : String
  arity : Nat
  proof : ProofKind

/-- This is a candidate selection only. The shipped checker must still
establish coverage of every law before returning a verified verdict. -/
def candidate {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) (field : String) (certificates : List Certificate) :
    Option (Code Lynx.Term × Lynx.Term.FunTable) :=
  match field, certificates with
  | "ensures", [⟨"Elixir.SelfKillProofsTest.laws", "self_kill_is_final",
                  0, .selfKillAllRuns⟩] => decodeWire bytes wire
  | _, _ => none

theorem candidate_sound {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) (field : String) (certificates : List Certificate)
    (code : Code Lynx.Term) (table : Lynx.Term.FunTable)
    (accepted : candidate bytes wire field certificates = some (code, table)) :
    wire = encode bytes snapshot ∧
      Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch code) table 2)
        (.ok (.atom "true")) := by
  unfold candidate at accepted
  split at accepted
  · exact decodeWire_sound bytes wire code table accepted
  · contradiction

theorem candidate_metadata {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) (field : String) (certificates : List Certificate)
    (code : Code Lynx.Term) (table : Lynx.Term.FunTable)
    (accepted : candidate bytes wire field certificates = some (code, table)) :
    field = "ensures" ∧
      certificates = [⟨"Elixir.SelfKillProofsTest.laws", "self_kill_is_final",
        0, .selfKillAllRuns⟩] := by
  unfold candidate at accepted
  split at accepted <;> simp_all

theorem witness_field_rejected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) (certificates : List Certificate) :
    candidate bytes wire "reaches" certificates = none := by
  cases certificates <;> simp [candidate]

theorem witness_certificate_rejected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) :
    candidate bytes wire "ensures"
      [⟨"Elixir.SelfKillProofsTest.laws", "self_kill_is_final", 0, .witness⟩] = none := by
  rfl

theorem exact_candidate_selected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes) :
    candidate bytes (encode bytes snapshot) "ensures"
      [⟨"Elixir.SelfKillProofsTest.laws", "self_kill_is_final", 0, .selfKillAllRuns⟩] =
        some (expectation, reconstructedTable) := by
  simp [candidate, decodeWire, checkWire]

theorem extra_certificate_rejected {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (wire : Wire Bytes) (field : String) (first second : Certificate) (rest : List Certificate) :
    candidate bytes wire field (first :: second :: rest) = none := by
  simp [candidate]

end LynxTest.ShenSelfKillCandidate

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillCandidate
