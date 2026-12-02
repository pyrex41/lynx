import Lynx.Shen.SequentialApply
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SequentialApply
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.lift_preserves_state
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.call_pure
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.apply_pure
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.call_sequential
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.nested_call_bound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.nested_pure_call_bound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.apply_sequential
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.apply_named_sequential
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SequentialApply.conditional_of_stable_requirement
