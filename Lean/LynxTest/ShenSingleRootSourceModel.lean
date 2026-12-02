import LynxTest.ProofAudit
import Lynx.Shen.SingleRootSourceModel

namespace LynxTest.ShenSingleRootSourceModel

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSafety Lynx.Shen.SingleRootSourceModel

private def hello : Value := .atom "hello"
private def later : Value := .atom "later"
private def code : List Instruction :=
  [.receive "received" (.equals (.literal hello)), .returnValue (.variable "received")]
private def initial : LocalState := .live [] code [later] [hello]
private def after : LocalState := .live [("received", hello)] [.returnValue (.variable "received")] [later] []
private def final : LocalState := .stopped [("received", hello)] [later] [] hello

private theorem safe : SafeState initial := by
  apply Safe.receive
  intro selected
  exact Safe.returnValue _ _ selected rfl
private theorem atoms : AtomState initial := .receive _ _ _ (.returnValue _)

/-- A receive and pending signal are both offered, in source order. -/
example : (sourceSteps initial).length = 2 := by decide

private theorem sourceRun : SourceRun initial [.receive 0 hello, .exit 0 hello] final := by
  apply SourceRun.step (next := after)
  · simp [sourceSteps, sourceOwn, selectAtom, initial, code, hello, after]
  · apply SourceRun.step (next := final)
    · simp [sourceSteps, sourceOwn, eval, lookup, after, final, hello]
    · exact .refl _

/-- A source-shaped schedule is a real Lynx run with the same mapped trace. -/
theorem sample_runtime : Run (runtime initial) ([.receive 0 hello, .exit 0 hello].map event) (runtime final) :=
  sourceRun_runtime sourceRun safe atoms

end LynxTest.ShenSingleRootSourceModel

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootSourceModel
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootSourceModel
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.lookup_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.atom_comparison
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.selectAtom_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceSteps_eq
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceStep_fragment
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.fragment_sourceStep
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceStuck_iff
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceRun_fragment
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.fragment_sourceRun
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceRun_iff_fragment
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceRun_verdict
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootSourceModel.sourceRun_runtime
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootSourceModel.sample_runtime
