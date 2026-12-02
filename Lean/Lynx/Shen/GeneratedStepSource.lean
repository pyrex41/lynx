module

public import Lynx.Shen.GeneratedStepSyntax

namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def eventSource : String := include_str "../../../Shen/shen/step_decoder_event.shen"
@[expose] public def indexSource : String := include_str "../../../Shen/shen/step_decoder_index.shen"
@[expose] public def stepSource : String := include_str "../../../Shen/shen/step_decoder_step.shen"
@[expose] public def stepValuesSource : String := include_str "../../../Shen/shen/step_decoder_step-values.shen"

/-- Exact bytes, including quoted literals; no JSON or Shen reader theorem is
claimed by this source identity check. -/
@[expose] public def stepSourceMatches (source : String) (procedure : Procedure) : Bool :=
  source == renderProcedure procedure ++ "\n"

set_option maxRecDepth 100000
set_option maxHeartbeats 0

public theorem event_source_exact : stepSourceMatches eventSource eventProcedure = true := by decide +kernel
public theorem index_source_exact : stepSourceMatches indexSource indexProcedure = true := by decide +kernel
public theorem step_source_exact : stepSourceMatches stepSource stepProcedure = true := by decide +kernel
public theorem stepValues_source_exact : stepSourceMatches stepValuesSource stepValuesProcedure = true := by decide +kernel

end Lynx.Shen.GeneratedShenSyntax
