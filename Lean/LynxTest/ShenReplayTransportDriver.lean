module
import Lynx.Shen.ReplayTransportDriver
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport Lynx.Shen.GeneratedShenSyntax

/-- Reordering keys changes the object representation, but both orders bridge
into the corresponding driver encodings. -/
example : toSValue (decode String.fromUTF8Lossy
    (encode String.toByteArray (stepValueReversed (indexLexeme 1) (.exit "λ")))) =
    some (fieldObjectEncoding [("event", portableEventTransport (.exit "λ")),
      ("index", portableIndexTransport 1)]) :=
  utf8_reversed_step_to_source 1 (.exit "λ") (by decide)

example : toSValue (decode String.fromUTF8Lossy
    (encode String.toByteArray (stepValue (indexLexeme 1) (.exit "λ")))) =
    some (canonicalStepObject 1 (.exit "λ")) :=
  utf8_step_to_source 1 (.exit "λ") (by decide)

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReplayTransportDriver
