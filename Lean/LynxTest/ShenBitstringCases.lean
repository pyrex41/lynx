import Lynx.Shen.BitstringCases
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.BitstringCases
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.split
