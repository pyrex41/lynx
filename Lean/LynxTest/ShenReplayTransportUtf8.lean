module
import Lynx.Shen.ReplayTransportUtf8
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport

example : decode String.fromUTF8Lossy (encode String.toByteArray
    (.array (.cons (.text "λ😀") (.cons (.integer "-12") .nil)))) =
    expected (.array (.cons (.text "λ😀") (.cons (.integer "-12") .nil))) :=
  utf8_decode_encode _

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReplayTransportUtf8
