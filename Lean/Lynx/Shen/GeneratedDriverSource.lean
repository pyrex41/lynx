module

public import Lynx.Shen.GeneratedDriverSyntax
public import Lynx.Shen.GeneratedReceiveSource

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 100000
set_option maxHeartbeats 0

@[expose] public def driverSource0 : String :=
  include_str "../../../Shen/shen/replay_driver_0.shen"

public theorem replay_source_tokens : procedureSourceMatches driverSource0 replayProcedure = true := by
  decide +kernel

@[expose] public def driverSource1 : String :=
  include_str "../../../Shen/shen/replay_driver_1.shen"

public theorem startRoute_source_tokens : procedureSourceMatches driverSource1 startRouteProcedure = true := by
  decide +kernel

@[expose] public def driverSource2 : String :=
  include_str "../../../Shen/shen/replay_driver_2.shen"

public theorem stepFound_source_tokens : procedureSourceMatches driverSource2 stepFoundProcedure = true := by
  decide +kernel

@[expose] public def driverSource3 : String :=
  include_str "../../../Shen/shen/replay_driver_3.shen"

public theorem next_source_tokens : procedureSourceMatches driverSource3 nextProcedure = true := by
  decide +kernel

@[expose] public def driverSource4 : String :=
  include_str "../../../Shen/shen/replay_driver_4.shen"

public theorem stepRoute_source_tokens : procedureSourceMatches driverSource4 stepRouteProcedure = true := by
  decide +kernel

@[expose] public def driverSource5 : String :=
  include_str "../../../Shen/shen/replay_driver_5.shen"

public theorem transitionFound_source_tokens : procedureSourceMatches driverSource5 transitionFoundProcedure = true := by
  decide +kernel

@[expose] public def driverSource6 : String :=
  include_str "../../../Shen/shen/replay_driver_6.shen"

public theorem eventMatches_source_tokens : procedureSourceMatches driverSource6 eventMatchesProcedure = true := by
  decide +kernel

@[expose] public def driverSource7 : String :=
  include_str "../../../Shen/shen/replay_driver_7.shen"

public theorem selected_source_tokens : procedureSourceMatches driverSource7 selectedProcedure = true := by
  decide +kernel

@[expose] public def driverSource8 : String :=
  include_str "../../../Shen/shen/replay_driver_8.shen"

public theorem selectionRoute_source_tokens : procedureSourceMatches driverSource8 selectionRouteProcedure = true := by
  decide +kernel

@[expose] public def driverSource9 : String :=
  include_str "../../../Shen/shen/replay_driver_9.shen"

public theorem finished_source_tokens : procedureSourceMatches driverSource9 finishedProcedure = true := by
  decide +kernel

end Lynx.Shen.GeneratedShenSyntax
