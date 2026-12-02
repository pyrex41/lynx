import Lynx.Shen.AtomCases
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.AtomCases
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.AtomCases.split
