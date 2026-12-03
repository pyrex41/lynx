module

public import Lynx.Shen.GeneratedStepEval
public import Lynx.Shen.GeneratedShenSource
public import Lynx.Shen.ReplayTransportDriver
public import LynxTest.ShenSelfKillSingle
meta import LynxTest.ProofAudit

/-! Source audit for the exact comparator used by the generated single-law
probe. The external equality primitive is modeled over finite Shen values;
actual native primitive, reader, JSON decoder and wrapper are separate. -/
@[expose] public section
namespace LynxTest.ShenSelfKillSourceCompare

open Lynx.Shen.GeneratedShenSyntax

def source : String := include_str "../../Shen/shen/self_kill_source_compare.shen"

def rule : Rule :=
  ⟨"scx.source-compare",
    .list [.variable "Input", .variable "Expected"],
    .call "if" [.call "=" [.variable "Input", .variable "Expected"],
      .list [.token "candidate-only", .token "all-runs"], .list [.token "rejected"]]⟩

set_option maxRecDepth 100000 in
theorem source_tokens : sourceMatches source rule = true := by decide +kernel

/-- Model the Shen equality primitive as an explicit Boolean callback. -/
def structuralPrimitive (equal : SValue → SValue → Bool)
    (name : String) (args : List SValue) : Option SValue :=
  match name, args with
  | "=", [left, right] => some (.symbol (if equal left right then "true" else "false"))
  | _, _ => none

def evaluateSource (equal : SValue → SValue → Bool) (input : SValue) : Option SValue :=
  if sourceMatches source rule then
    match matchPattern rule.pattern input [] with
    | some bindings => evalStep (structuralPrimitive equal) 12 rule.body bindings
    | none => some (.list [])
  else none

set_option maxHeartbeats 2000000 in
theorem source_comparison (equal : SValue → SValue → Bool) (input expected : SValue) :
    evaluateSource equal (.list [input, expected]) =
      some (if equal input expected then .list [.symbol "candidate-only", .symbol "all-runs"]
        else .list [.symbol "rejected"]) := by
  rw [evaluateSource, source_tokens]
  cases h : equal input expected <;>
  simp [rule, matchPattern, matchList,
    Lynx.Shen.GeneratedShenSyntax.bind, lookup,
    evalStep, callStep, stepProcedures, eventProcedure, indexProcedure, stepValuesProcedure,
    stepProcedure, structuralPrimitive, stepToken, h]

theorem rejects_false (equal : SValue → SValue → Bool) (input expected : SValue)
    (notEqual : equal input expected = false) :
    evaluateSource equal (.list [input, expected]) = some (.list [.symbol "rejected"]) := by
  simp [source_comparison, notEqual]

/-- Under the modeled structural equality callback, a source-level candidate
is possible only when the whole compared Shen value is identical. -/
theorem source_accepts_only_equal (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (input expected : SValue)
    (accepted : evaluateSource equal (.list [input, expected]) =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    input = expected := by
  cases h : equal input expected with
  | true => exact sound input expected h
  | false =>
    rw [rejects_false equal input expected h] at accepted
    simp at accepted

/-- No deterministic projection of the compared parsed value can differ.
This is a statement about the modeled Shen value, not JSON byte parsing. -/
theorem accepted_same_projection {α : Type} (project : SValue → α)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right) (input expected : SValue)
    (accepted : evaluateSource equal (.list [input, expected]) =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    project input = project expected :=
  congrArg project (source_accepts_only_equal equal sound input expected accepted)

/-- Composition with the existing structural transport decoder: accepted
source evaluation identifies the entire decoded Shen value with the value of
the fresh single-law snapshot. -/
theorem accepted_transport_projection {Bytes : Type} (unbytes : Bytes → String)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (wire : Lynx.Shen.ReplayTransport.Wire Bytes) (input expected : SValue)
    (decoded : Lynx.Shen.ReplayTransport.toSValue
      (Lynx.Shen.ReplayTransport.decode unbytes wire) = some input)
    (snapshot : Lynx.Shen.ReplayTransport.toSValue
      (Lynx.Shen.ReplayTransport.expected LynxTest.ShenSelfKillSingle.snapshot) = some expected)
    (accepted : evaluateSource equal (.list [input, expected]) =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    Lynx.Shen.ReplayTransport.toSValue (Lynx.Shen.ReplayTransport.decode unbytes wire) =
      Lynx.Shen.ReplayTransport.toSValue
        (Lynx.Shen.ReplayTransport.expected LynxTest.ShenSelfKillSingle.snapshot) := by
  rw [decoded, snapshot, source_accepts_only_equal equal sound input expected accepted]

/-- The source comparison identifies the modeled decoded value, and the
independently reconstructed single-closure program has the all-runs law.
This theorem does not claim the native source reader or equality primitive
implements the modeled callback. -/
theorem accepted_projection_and_all_runs {Bytes : Type} (unbytes : Bytes → String)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (wire : Lynx.Shen.ReplayTransport.Wire Bytes) (input expected : SValue)
    (decoded : Lynx.Shen.ReplayTransport.toSValue
      (Lynx.Shen.ReplayTransport.decode unbytes wire) = some input)
    (snapshot : Lynx.Shen.ReplayTransport.toSValue
      (Lynx.Shen.ReplayTransport.expected LynxTest.ShenSelfKillSingle.snapshot) = some expected)
    (accepted : evaluateSource equal (.list [input, expected]) =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    Lynx.Shen.ReplayTransport.toSValue (Lynx.Shen.ReplayTransport.decode unbytes wire) =
      Lynx.Shen.ReplayTransport.toSValue
        (Lynx.Shen.ReplayTransport.expected LynxTest.ShenSelfKillSingle.snapshot) ∧
    Lynx.concurrent
      (Lynx.apply (fun dispatch =>
        LynxTest.ShenSelfKillReconstruct.denote dispatch LynxTest.ShenSelfKillReconstruct.expectation)
        LynxTest.ShenSelfKillSingle.singleTable 2) (.ok (.atom "true")) :=
  ⟨accepted_transport_projection unbytes equal sound wire input expected decoded snapshot accepted,
    LynxTest.ShenSelfKillSingle.single_all_runs⟩

end LynxTest.ShenSelfKillSourceCompare

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillSourceCompare
