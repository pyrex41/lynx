import LynxTest.ClosedReachesBinding
import LynxTest.ClosedTrueGeneratedAudit

/-! A proposed typed boundary, not an implementation of Shen or its parser.
The caller must establish the meaning of the pure premise and the decoded
helper independently. Unknown and malformed inputs are not evidence that a
premise is false, and neither is accepted.

Runner's pure requirement is an equality to `Except.ok Term.true`. In
particular an exception makes the hypothesis uninhabited; it does not execute
the expectation or constitute a failure of that computation. -/
namespace LynxTest.GuardedClosedReaches

open Lynx.Shen.ClosedReachesBinding
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReplay

inductive GuardDecision where
  | isTrue | notTrue | unknown | malformed
  deriving DecidableEq

/-- Metadata and helper syntax are checked even on the vacuous path. This
does not establish that the JSON is the frontend's actual output. -/
def wellFormed (r : Request) : Bool :=
  r.lawModule == r.sourceModule ++ ".laws" &&
  r.certificateModule == r.lawModule &&
  r.certificateName == r.lawName &&
  r.certificateArity == 0 &&
  (Lynx.Shen.SingleRootJson.decode r.source r.sourceModule r.helperName).isSome

def accepts (r : Request) : GuardDecision → Bool
  | .isTrue => Lynx.Shen.ClosedReachesBinding.accepts r
  | .notTrue => wellFormed r
  | .unknown | .malformed => false

/-- Independent semantic evidence, not a classification inferred from the
decision tag or an unsuccessful attempt to evaluate the premise. -/
def justified (premise : Except Lynx.Exception Lynx.Term) : GuardDecision → Prop
  | .isTrue => premise = .ok Lynx.Term.true
  | .notTrue => premise ≠ .ok Lynx.Term.true
  | .unknown | .malformed => False

/-- A fixed-depth version of Runner's theorem, stronger than its existential
depth goal. On the positive path the witness is for the original helper; on
the negative path the implication is vacuous. -/
theorem sound (r : Request) (core : Core) (code : List Instruction)
    (decoded : Lynx.Shen.SingleRootJson.decode r.source r.sourceModule r.helperName = some (core, code))
    (source : Lynx.Result Lynx.Term) (denoted : denote core = some source)
    (premise : Except Lynx.Exception Lynx.Term) (decision : GuardDecision)
    (evidence : justified premise decision) (accepted : accepts r decision = true) :
    premise = .ok Lynx.Term.true → Lynx.reachable source (.ok Lynx.Term.true) := by
  intro hypothesis
  cases decision with
  | isTrue => exact Lynx.Shen.ClosedReachesBinding.sound r core code decoded source denoted accepted
  | notTrue => exact False.elim (evidence hypothesis)
  | unknown => cases evidence
  | malformed => cases evidence

private def trace : List Choice :=
  [⟨0, .self 0⟩, ⟨0, .send 0 0 (.atom "true")⟩,
   ⟨0, .handle 0 0 (.atom "true")⟩, ⟨0, .receive 0 (.atom "true")⟩,
   ⟨0, .exit 0 (.atom "true")⟩]

private def request : Request :=
  ⟨LynxTest.ClosedTrueJson.fixture, "Erlang.lynx_self_roundtrip", "run",
   "Erlang.lynx_self_roundtrip.laws", "law",
   "Erlang.lynx_self_roundtrip.laws", "law", 0, trace⟩

example : accepts request .isTrue = true := by decide +kernel
example : accepts request .notTrue = true := by decide +kernel
example : accepts {request with trace := []} .isTrue = false := by decide +kernel
example : accepts {request with trace := []} .notTrue = true := by decide +kernel
example : accepts request .unknown = false := rfl
example : accepts request .malformed = false := rfl
example : accepts {request with certificateName := "wrong"} .notTrue = false := by decide +kernel
example : accepts {request with source := .null} .notTrue = false := by decide +kernel
example : justified (.ok (.atom "true")) .isTrue := rfl
example : justified (.ok (.atom "false")) .notTrue := by simp [justified, Lynx.Term.true]
example : justified (.error (Lynx.Exception.error (.atom "badarg"))) .notTrue := by simp [justified]

/-- Runner's existential depth goal for a genuine generated helper, with a
pure premise parameter. The dispatcher condition is supplied independently. -/
theorem generated_guarded (premise : Except Lynx.Exception Lynx.Term)
    (dispatch : Nat → Lynx.Dispatcher) (depth : Nat)
    (inner : (dispatch depth).inner ≠ none) :
    premise = .ok Lynx.Term.true →
      ∃ d, Lynx.reachable (Erlang.lynx_closed_true_generated.«run/0» (dispatch d))
        (.ok Lynx.Term.true) := by
  intro _
  exact ⟨depth, LynxTest.ClosedTrueGeneratedAudit.generated_reaches (dispatch depth) inner⟩

end LynxTest.GuardedClosedReaches

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.GuardedClosedReaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.GuardedClosedReaches.sound
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.GuardedClosedReaches.generated_guarded
