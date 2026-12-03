module
import Lynx.Shen.ReplayTransportTrace
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport Lynx.Shen.GeneratedShenSyntax

private def mixed : List OrderedStep :=
  [(false, ⟨0, by decide⟩, .self), (true, ⟨1, by decide⟩, .exit "λ")]

example : toSValue (decode String.fromUTF8Lossy (encode String.toByteArray (traceValue mixed))) =
    some (.list [.symbol "ja", .list [canonicalStepObject 0 .self,
      fieldObjectEncoding [("event", portableEventTransport (.exit "λ")),
        ("index", portableIndexTransport 1)]]]) := trace_to_source mixed

example (external : String → List SValue → Option SValue) :
    DecodedNodes external (traceNodes mixed) := trace_nodes_decoded external mixed

example : toSValue (decode String.fromUTF8Lossy (encode String.toByteArray (traceValue []))) =
    some (.list [.symbol "ja", .list []]) := trace_to_source []

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``trace_driver_first_step
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReplayTransportTrace
