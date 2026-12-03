import Lynx.Shen.ShenBitstringInduction
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ShenBitstringInduction
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.short_match
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.full_match
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.aligned_induct
