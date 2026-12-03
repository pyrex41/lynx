import Lynx.Shen.DictionaryRoundtrip
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.DictionaryRoundtrip
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryRoundtrip.put_get
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryRoundtrip.erase_get
