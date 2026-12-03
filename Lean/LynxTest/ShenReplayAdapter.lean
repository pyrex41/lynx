module
import Lynx.Shen.ReplayAdapter
public meta import LynxTest.ProofAudit

open Lynx.Shen.ReplayTransport

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``indexed_trace_replays
  LynxTest.ProofAudit.checkDeclaration ``driver_binds_typed_replay
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReplayAdapter
