import Lynx.Shen.IntegerSign
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.IntegerSign
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.split
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.compareZero
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.zeroDivisor
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.lowBit
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.unitDivisor
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.comparisonCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.singletonInterval
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.intervalExcludes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.subtractInteger
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInduction
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInductionFrom
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInductionFromTwo
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeReturnInduction
