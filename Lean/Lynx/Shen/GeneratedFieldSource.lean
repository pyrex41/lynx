module

public import Lynx.Shen.GeneratedFieldSyntax

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 100000
set_option maxHeartbeats 0

@[expose] public def entriesSource : String :=
  include_str "../../../Shen/shen/field_helper_entries.shen"

public theorem entries_source_tokens : procedureSourceMatches entriesSource entriesProcedure = true := by
  decide +kernel

@[expose] public def getListSource : String :=
  include_str "../../../Shen/shen/field_helper_get-list.shen"

public theorem getList_source_tokens : procedureSourceMatches getListSource getListProcedure = true := by
  decide +kernel

@[expose] public def getSource : String :=
  include_str "../../../Shen/shen/field_helper_get.shen"

public theorem get_source_tokens : procedureSourceMatches getSource getProcedure = true := by
  decide +kernel

@[expose] public def keysOkSource : String :=
  include_str "../../../Shen/shen/field_helper_keys-ok.shen"

public theorem keysOk_source_tokens : procedureSourceMatches keysOkSource keysOkProcedure = true := by
  decide +kernel

@[expose] public def fieldsSource : String :=
  include_str "../../../Shen/shen/field_helper_fields.shen"

public theorem fields_source_tokens : procedureSourceMatches fieldsSource fieldsProcedure = true := by
  decide +kernel

end Lynx.Shen.GeneratedShenSyntax
