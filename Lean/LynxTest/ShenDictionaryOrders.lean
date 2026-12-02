import Lynx.Shen.DictionaryOrders
import LynxTest.ProofAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.DictionaryOrders
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryOrders.get_entries
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryOrders.get_keys
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryOrders.get_matching_keys
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryOrders.erase_entries
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.DictionaryOrders.all_projection_orders
