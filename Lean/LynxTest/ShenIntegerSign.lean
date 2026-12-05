import Lynx.Shen.IntegerSign
import LynxTest.ProofAudit

-- The bounded-integer guard uses a strict upper cut at successor Upper.
theorem boundedIntegerCutTrue (n lower upper : Int)
    (low : lower ≤ n) (high : n < upper + 1) : lower ≤ n ∧ n ≤ upper := by omega

theorem boundedIntegerCutFalse (n lower upper : Int)
    (outside : n < lower ∨ upper + 1 ≤ n) : ¬ (lower ≤ n ∧ n ≤ upper) := by omega

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``boundedIntegerCutTrue
  LynxTest.ProofAudit.checkDeclaration ``boundedIntegerCutFalse
  LynxTest.ProofAudit.checkModule `Lynx.Shen.IntegerSign
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.split
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.unaryPlusFloat
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.floatOfFloat
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.absNonnegative
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.cutSeparates
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.offsetCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.negationCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.absNegative
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.integerUnitIdentities
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.integerMultiplicationCommutes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.squareCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.squarePositiveCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.productSameSignCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.productOppositeSignCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.compareZero
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.zeroDivisor
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.lowBit
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.unitDivisor
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.comparisonCut
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.singletonInterval
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.intervalExcludes
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.subtractInteger
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.subtractAddCancel
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInduction
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInductionFrom
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeInductionFromTwo
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerSign.nonnegativeReturnInduction
