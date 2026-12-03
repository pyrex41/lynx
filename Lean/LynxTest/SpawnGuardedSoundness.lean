import LynxTest.SpawnCertificateBinding
import LynxTest.ProofAudit

/-! A guard may be added *after* the ordinary spawn checks, not in place of
them. This is a conditional semantic interface, not a proof that the JSON
decoder or Shen recognizer implements it. -/
namespace LynxTest.SpawnGuardedSoundness

open Lynx LynxTest

/-- The phase invariant retains both the matching certificate and the exact
helper/table/depth agreement. A pure requirement is never run by the scheduler. -/
def Phase (facts : SpawnCertificateBinding.Facts) (message : String)
    (helper : Dispatcher → Result) (table : Term.FunTable) (depth : Nat) : Prop :=
  SpawnCertificateBinding.certificate facts = some message ∧
  Lynx.apply helper table depth = SpawnLiteralGeneral.program message

/-- Runner's pure requirement is an `Except.ok true` hypothesis; its
concurrent conclusion has an existential depth. Agreement is needed only when
the guard holds, but must still include the chosen helper, table, and depth. -/
theorem guarded (requirement : Except Exception Term)
    (facts : SpawnCertificateBinding.Facts) (message : String)
    (helper : Dispatcher → Result) (table : Term.FunTable) (depth : Nat)
    (phase : requirement = .ok Term.true → Phase facts message helper table depth)
    (requires : requirement = .ok Term.true) :
    ∃ depth, concurrent (Lynx.apply helper table depth) (.ok Term.true) := by
  obtain ⟨_, agreement⟩ := phase requires
  exact ⟨depth, agreement ▸ SpawnLiteralGeneral.all_runs message⟩

/-- Named zero-argument pure literals, as emitted by Runner's pure helper path. -/
def literalRequires (value : Term) : Except Exception Term := .ok value

theorem true_guard (facts : SpawnCertificateBinding.Facts) (message : String)
    (helper : Dispatcher → Result) (table : Term.FunTable) (depth : Nat)
    (phase : Phase facts message helper table depth)
    (requires : literalRequires Term.true = .ok Term.true) :
    ∃ depth, concurrent (Lynx.apply helper table depth) (.ok Term.true) :=
  guarded _ _ _ _ _ _ (fun _ => phase) requires

/-- False and non-true literals are vacuous in Runner's theorem statement, but
this observation alone does not validate skipping admission or binding checks. -/
theorem nontrue_guard (value : Term) (different : value ≠ Term.true)
    (helper : Dispatcher → Result) (table : Term.FunTable)
    (requires : literalRequires value = .ok Term.true) :
    ∃ depth, concurrent (Lynx.apply helper table depth) (.ok Term.true) := by
  exact False.elim (different (Except.ok.inj requires))

def normalizedHelper (message : String) (_ : Dispatcher) : Result :=
  SpawnLiteralGeneral.program message

theorem fixture_phase :
    Phase SpawnCertificateBinding.fixture "hello" (normalizedHelper "hello")
      Erlang.program.fun_table 3 :=
  ⟨SpawnCertificateBinding.fixture_certificate, rfl⟩

theorem fixture_guarded
    (requires : literalRequires Term.true = .ok Term.true) :
    ∃ depth, concurrent
      (Lynx.apply (normalizedHelper "hello") Erlang.program.fun_table depth)
      (.ok Term.true) :=
  true_guard _ _ _ _ _ fixture_phase requires

/-- Concrete generated-helper wiring is independently established at depth 3;
no equality with the normalized helper is claimed. -/
theorem generated_fixture_guarded
    (_requires : literalRequires Term.true = .ok Term.true) :
    SpawnCertificateBinding.certificate SpawnCertificateBinding.fixture = some "hello" ∧
    ∃ depth, concurrent
      (Lynx.apply Erlang.spawn_send_probe.«run/0» Erlang.program.fun_table depth)
      (.ok Term.true) :=
  ⟨SpawnCertificateBinding.fixture_certificate, 3, SpawnSendAllRuns.generated_all_runs⟩

theorem fixture_false
    (requires : literalRequires Term.false = .ok Term.true) :
    ∃ depth, concurrent
      (Lynx.apply (normalizedHelper "hello") Erlang.program.fun_table depth)
      (.ok Term.true) := by
  apply nontrue_guard Term.false (by simp [Term.false, Term.true]) _ _ requires

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.SpawnGuardedSoundness

end LynxTest.SpawnGuardedSoundness
