module

public import Lynx.Shen.GeneratedReceiveSyntax

namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def selectSource : String :=
  include_str "../../../Shen/shen/single_root_replay_select.shen"
@[expose] public def keepSource : String :=
  include_str "../../../Shen/shen/single_root_replay_keep.shen"
@[expose] public def receivedSource : String :=
  include_str "../../../Shen/shen/single_root_replay_received.shen"
@[expose] public def receiveSource : String :=
  include_str "../../../Shen/shen/single_root_replay_receive.shen"

@[expose] public def procedureSourceMatches (source : String) (procedure : Procedure) : Bool :=
  (lex source != none) && (lex source == lex (renderProcedure procedure))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public theorem select_source_tokens : procedureSourceMatches selectSource selectProcedure = true := by
  decide +kernel
public theorem keep_source_tokens : procedureSourceMatches keepSource keepProcedure = true := by
  decide +kernel
public theorem received_source_tokens : procedureSourceMatches receivedSource receivedProcedure = true := by
  decide +kernel
public theorem receive_source_tokens : procedureSourceMatches receiveSource receiveProcedure = true := by
  decide +kernel

end Lynx.Shen.GeneratedShenSyntax
