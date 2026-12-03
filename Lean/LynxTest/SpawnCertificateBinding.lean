import LynxTest.SpawnLiteralGeneral
import LynxTest.SpawnSendAllRuns

/-! A finite interface for the binding facts extracted from the spawn/send
shape. These facts are not a decoder: in particular, this module does not prove
that a Shen recognizer extracts them from JSON or that an interpreter agrees
with generated Lean. The table capture is in a separate scope from the parent
and closure binders.
-/
namespace LynxTest.SpawnCertificateBinding

open Lynx

structure Facts where
  parentBinder : String
  closureCapture : String
  closureBinder : String
  spawnArgument : String
  childParameter : String
  sendTarget : String
  tableCapture : String
  tableArgument : String
  closureModule : String
  tableModule : String
  closureName : String
  tableName : String
  childName : String
  closureArity : Nat
  tableArity : Nat
  closureCaptureCount : Nat
  tableCaptureCount : Nat
  tableArgumentCount : Nat
  childParameterCount : Nat
  closureExternal : Bool
  sendLiteral : String
  receiveLiteral : String
  deriving DecidableEq, Repr

/-- Equality constraints correspond to uses of each binder and to the
dispatcher key; the parent and closure binders must not shadow one another. -/
def Matches (f : Facts) : Prop :=
  f.parentBinder = f.closureCapture ∧
  f.parentBinder ≠ f.closureBinder ∧
  f.closureBinder = f.spawnArgument ∧
  f.childParameter = f.sendTarget ∧
  f.tableCapture = f.tableArgument ∧
  f.closureModule = f.tableModule ∧
  f.closureName = f.tableName ∧ f.closureName = f.childName ∧
  f.closureArity = 0 ∧ f.tableArity = 0 ∧
  f.closureCaptureCount = 1 ∧ f.tableCaptureCount = 1 ∧
  f.tableArgumentCount = 1 ∧ f.childParameterCount = 1 ∧
  f.closureExternal = false ∧
  f.sendLiteral = f.receiveLiteral

instance (f : Facts) : Decidable (Matches f) := by
  unfold Matches
  infer_instance

/-- The normalized computation forgets all local and dispatcher names. -/
def certificate (f : Facts) : Option String :=
  if Matches f then some f.sendLiteral else none

theorem certificate_some_iff (f : Facts) (message : String) :
    certificate f = some message ↔ Matches f ∧ f.sendLiteral = message := by
  simp [certificate]

/-- Two successfully recognized fact sets are equivalent exactly when they
retain the same literal. This quotient does not identify rejected inputs with
successful ones. -/
def Equivalent (a b : Facts) : Prop := certificate a = certificate b

theorem equivalent_of_matches (a b : Facts) (ha : Matches a) (hb : Matches b)
    (hliteral : a.sendLiteral = b.sendLiteral) : Equivalent a b := by
  simp [Equivalent, certificate, ha, hb, hliteral]

def rename (ρ : String → String) (f : Facts) : Facts :=
  { f with
    parentBinder := ρ f.parentBinder
    closureCapture := ρ f.closureCapture
    closureBinder := ρ f.closureBinder
    spawnArgument := ρ f.spawnArgument
    childParameter := ρ f.childParameter
    sendTarget := ρ f.sendTarget
    tableCapture := ρ f.tableCapture
    tableArgument := ρ f.tableArgument
    closureModule := ρ f.closureModule
    tableModule := ρ f.tableModule
    closureName := ρ f.closureName
    tableName := ρ f.tableName
    childName := ρ f.childName }

theorem matches_rename (ρ : String → String) (inj : Function.Injective ρ) (f : Facts) :
    Matches (rename ρ f) ↔ Matches f := by
  simp [Matches, rename, inj.eq_iff]

theorem certificate_rename (ρ : String → String) (inj : Function.Injective ρ)
    (f : Facts) : Equivalent (rename ρ f) f := by
  by_cases h : Matches f
  · have hr := (matches_rename ρ inj f).2 h
    simp only [Equivalent, certificate, h, hr, ite_true]
    rfl
  · have hr : ¬ Matches (rename ρ f) := fun hm => h ((matches_rename ρ inj f).1 hm)
    simp [Equivalent, certificate, h, hr]

/-- The computation selected by the extracted literal, after binding checks. -/
def normalized (f : Facts) : Option Result :=
  (certificate f).map SpawnLiteralGeneral.program

theorem recognized_normalized (f : Facts) (message : String)
    (recognized : certificate f = some message) :
    normalized f = some (SpawnLiteralGeneral.program message) := by
  simp [normalized, recognized]

/-- The recognized matching facts justify the *normalized model's* all-runs
property; they do not by themselves connect it to generated code. -/
theorem recognized_all_runs (f : Facts) (message : String)
    (recognized : certificate f = some message) :
    ∃ program, normalized f = some program ∧ concurrent program (.ok Term.true) := by
  exact ⟨_, recognized_normalized f message recognized, SpawnLiteralGeneral.all_runs message⟩

/-- Binding facts transcribed from `spawn_send_request.json`; `"1"` represents
the numeric JSON variable name 1 in this abstract, string-named interface. -/
def fixture : Facts := {
  parentBinder := "Parent", closureCapture := "Parent"
  closureBinder := "1", spawnArgument := "1"
  childParameter := "Parent", sendTarget := "Parent"
  tableCapture := "cap1", tableArgument := "cap1"
  closureModule := "spawn_send_probe", tableModule := "spawn_send_probe"
  closureName := "-run/0-fun-0-", tableName := "-run/0-fun-0-"
  childName := "-run/0-fun-0-", closureArity := 0, tableArity := 0
  closureCaptureCount := 1, tableCaptureCount := 1
  tableArgumentCount := 1, childParameterCount := 1
  closureExternal := false, sendLiteral := "hello", receiveLiteral := "hello"
}

theorem fixture_certificate : certificate fixture = some "hello" := by decide

example : certificate { fixture with sendTarget := "other" } = none := by decide
example : certificate { fixture with tableName := "other" } = none := by decide
example : certificate { fixture with receiveLiteral := "other" } = none := by decide
example : certificate { fixture with closureBinder := "Parent", spawnArgument := "Parent" } =
    none := by decide

/-- The generated example is checked independently of the matching-facts model. -/
theorem fixture_generated_all_runs :
    concurrent
      (Erlang.spawn_send_probe.«run/0» (Dispatcher.ofTable Erlang.program.fun_table 3))
      (.ok Term.true) :=
  SpawnSendAllRuns.generated_all_runs

/-- Both checks hold for the transcribed example. This is not an equality
between the generated computation and the normalized one. -/
theorem fixture_checks :
    normalized fixture = some (SpawnLiteralGeneral.program "hello") ∧
    concurrent
      (Erlang.spawn_send_probe.«run/0» (Dispatcher.ofTable Erlang.program.fun_table 3))
      (.ok Term.true) :=
  ⟨recognized_normalized fixture "hello" fixture_certificate, fixture_generated_all_runs⟩

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.SpawnCertificateBinding

end LynxTest.SpawnCertificateBinding
