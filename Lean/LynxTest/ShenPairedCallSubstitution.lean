module

public meta import LynxTest.ProofAudit
import Lynx.Shen.ScopedReturnFacts
import Lynx.Modules.Erlang.erlang.Guards

/-! Semantic core of paired witness substitution. This does not claim that
Shen's syntactic substitution, admissibility checks, or source closure checks
implement these hypotheses. In particular, a single deterministic evaluator and
an identical resolved call (including all arguments) are essential. -/

namespace LynxTest.ShenPairedCallSubstitution

open Lynx Lynx.Shen.ScopedReturnFacts Erlang.erlang

/-- The two proofs must refer to the same resolved call under the same
valuation. `body` is the meaning of the proposition in the witness scope;
the conclusion is its meaning after a sound, capture-free substitution. -/
theorem pairedCallSubstitution
    (evaluate : Call → Lynx.Shen.Evaluation Term)
    (call : Call) (replacement : Term) (body : Term → Prop)
    (replacementReturns : Evaluates evaluate (call, replacement))
    (witnesses : ∃ witness, Evaluates evaluate (call, witness) ∧ body witness) :
    body replacement := by
  obtain ⟨witness, witnessReturns, holds⟩ := witnesses
  have same : witness = replacement := by
    have h := witnessReturns.symm.trans replacementReturns
    exact Lynx.Shen.Evaluation.returned.inj h
  simpa only [same] using holds

/-- This is the concrete meaning of a radix summary, conditional on the digit
and tuple bounds proved by the caller. It accepts arbitrary runtime terms in
the tuple and as the replacement, not merely literal or structural values. -/
theorem radixSummaryWriteRead (entries : Array Term) (value : Term) (digit : Int)
    (digitBounds : 0 ≤ digit ∧ digit < 16) (size : 16 ≤ entries.size) :
    («setelement/3» (.integer (digit + 1)) (.tuple entries) value >>=
      «element/2» (.integer (digit + 1))) = .ok value := by
  have valid : 1 ≤ digit + 1 ∧ digit + 1 ≤ entries.size := by omega
  simp [«setelement/3», valid, «element/2»]

/-- Pairing works even when the selected return is an updated radix tuple;
the hypothesis binds the summary to the actual returned tuple. -/
theorem pairedRadixSummary
    (evaluate : Call → Lynx.Shen.Evaluation Term) (call : Call)
    (entries updated : Array Term) (value : Term) (digit : Int)
    (body : Term → Prop)
    (digitBounds : 0 ≤ digit ∧ digit < 16) (size : 16 ≤ entries.size)
    (sourceWrite : «setelement/3» (.integer (digit + 1)) (.tuple entries) value =
      .ok (.tuple updated))
    (replacementReturns : Evaluates evaluate (call, .tuple updated))
    (witnesses : ∃ witness, Evaluates evaluate (call, witness) ∧ body witness) :
    body (.tuple updated) ∧
      «element/2» (.integer (digit + 1)) (.tuple updated) = .ok value := by
  constructor
  · exact pairedCallSubstitution evaluate call (.tuple updated) body replacementReturns witnesses
  · have read := radixSummaryWriteRead entries value digit digitBounds size
    rw [sourceWrite] at read
    exact read

end LynxTest.ShenPairedCallSubstitution

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenPairedCallSubstitution
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``LynxTest.ShenPairedCallSubstitution.pairedCallSubstitution #[``propext]
