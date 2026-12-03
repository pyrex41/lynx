module
import Lynx.Shen.ShenReplayDriverCoverage
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``selected_literal
  LynxTest.ProofAudit.checkDeclaration ``trace_driver_exact
  LynxTest.ProofAudit.checkDeclaration ``trace_driver_exact_goal
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ShenReplayDriverCoverage
