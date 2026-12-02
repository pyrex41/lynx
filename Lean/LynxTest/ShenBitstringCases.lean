import Lynx.Shen.BitstringCases
import Lynx.Term.Bitstring.Matching
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.BitstringCases
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.split
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.disjointGuards
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.numericConversionsBadarg
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.bitstringAfterInteger
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.wholeBitstring
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.wholeBinary
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.utf8Width
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.utf8PrefixBitSize
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.BitstringCases.utf8PrefixByteSize
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Term.Bitstring.matchUtf8_construct
