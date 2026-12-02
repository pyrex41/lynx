module
import Lynx.Shen.ReplayTransport
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport

example : decode id (encode id (.object (.cons "key" (.array (.cons (.integer "-12")
    (.cons (.text "λ") .nil))) .nil))) =
    expected (.object (.cons "key" (.array (.cons (.integer "-12")
      (.cons (.text "λ") .nil))) .nil)) := rfl

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReplayTransport
