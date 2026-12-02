module

public meta import LynxTest.ProofAudit
import Lynx.Shen.ScopedReturnFacts

namespace LynxTest.ShenScopedReturnFacts

open Lynx
open Lynx.Shen
open Lynx.Shen.ScopedReturnFacts

private def sampleCall : Call :=
  ⟨"Erlang.sample", "identity", [.integer 7]⟩

private def otherCall : Call :=
  ⟨"Erlang.sample", "identity", [.integer 8]⟩

private def sampleClaim : Claim := (sampleCall, .integer 7)

private def sampleEvaluator : Call → Evaluation Term
  | ⟨"Erlang.sample", "identity", [.integer 7]⟩ => .returned (.integer 7)
  | ⟨"Erlang.sample", "valid", [_]⟩ => .returned (.atom "true")
  | ⟨"Erlang.sample", "fixed", []⟩ => .returned (.atom "true")
  | _ => .blocked "unknown call"

private theorem sampleEvaluation : Evaluates sampleEvaluator sampleClaim := by
  simp [Evaluates, sampleEvaluator, sampleClaim, sampleCall]

private def sampleModel (call : Call) (value : Term) : Prop :=
  sampleEvaluator call = .returned value

private def sampleClaimModel (claim : Claim) : Prop := sampleModel claim.1 claim.2

private theorem sampleEvaluatorSound (claim : Claim)
    (evaluated : Evaluates sampleEvaluator claim) : sampleModel claim.1 claim.2 :=
  evaluated

private def fixedClaim : Claim :=
  (⟨"Erlang.sample", "fixed", []⟩, .atom "true")

private def witnessBody (value : Term) : ReturnGoal Claim :=
  .both (.returns (⟨"Erlang.sample", "valid", [value]⟩, .atom "true"))
    (.returns fixedClaim)

private theorem validEvaluation (value : Term) :
    Evaluates sampleEvaluator (⟨"Erlang.sample", "valid", [value]⟩, .atom "true") := rfl

private theorem fixedEvaluation : Evaluates sampleEvaluator fixedClaim := rfl

example : ReturnJudgment (Evaluates sampleEvaluator) (factsContext [sampleClaim])
    (.returns sampleClaim) := by
  exact fact_hypothesis (List.mem_cons_self ..)

example : sampleClaim ≠ (otherCall, .integer 7) := by
  intro equal
  injection equal with calls
  cases calls

example : sampleModel sampleCall (.integer 7) := by
  exact sampleEvaluatorSound sampleClaim sampleEvaluation

example : ∀ premise ∈ factsContext [sampleClaim], premise.Holds sampleClaimModel := by
  apply facts_context_sound
  intro claim member
  simp only [List.mem_singleton] at member
  subst claim
  exact sampleEvaluation

/-- A call-valued evaluator fact can be applied through an implication in one
unchanged context; the semantic conclusion follows from the explicit evaluator
soundness premise. -/
example : sampleModel sampleCall (.integer 7) := by
  let fact : ReturnJudgment (Evaluates sampleEvaluator) [] (.returns sampleClaim) :=
    .evaluate sampleEvaluation
  let identity : ReturnJudgment (Evaluates sampleEvaluator) []
      (.implies (.returns sampleClaim) (.returns sampleClaim)) :=
    .intro (.hypothesis (List.mem_cons_self ..))
  exact (apply_exact_call identity fact).sound sampleEvaluatorSound (by
    intro premise member
    simp at member)

/-- The existential witness occurs in the exact call key inside the branch.
The branch projects a witness independent claim, and that claim is proved in
the unchanged outer context. -/
example : ReturnJudgment (Evaluates sampleEvaluator) [] (.returns fixedClaim) := by
  let existsClaim : ReturnJudgment (Evaluates sampleEvaluator) []
      (.someTerm witnessBody) :=
    .someTermIntro (value := .nil)
      (.bothIntro (.evaluate (validEvaluation .nil)) (.evaluate fixedEvaluation))
  exact eliminate_scoped_witness existsClaim (fun _ =>
    .bothRight (.hypothesis (List.mem_cons_self ..)))

example : sampleModel fixedClaim.1 fixedClaim.2 := by
  let existsClaim : ReturnJudgment (Evaluates sampleEvaluator) []
      (.someTerm witnessBody) :=
    .someTermIntro (value := .nil)
      (.bothIntro (.evaluate (validEvaluation .nil)) (.evaluate fixedEvaluation))
  exact eliminate_scoped_witness_sound existsClaim (fun _ =>
    .bothRight (.hypothesis (List.mem_cons_self ..))) sampleEvaluatorSound (by
      intro premise member
      simp at member)

end LynxTest.ShenScopedReturnFacts

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ScopedReturnFacts #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkModule `LynxTest.ShenScopedReturnFacts #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.fact_hypothesis
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.facts_context_sound
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.apply_exact_call
    #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ScopedReturnFacts.eliminate_scoped_witness_sound
    #[``propext, ``Quot.sound]
