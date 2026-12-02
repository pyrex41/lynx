import Lynx.Shen.TupleCases
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.TupleCases
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.TupleCases.split
