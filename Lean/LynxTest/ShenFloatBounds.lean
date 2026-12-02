import Lynx.Shen.FloatBounds
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.FloatBounds
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.FloatBounds.endpointComparisons
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.FloatBounds.midpointWindow
