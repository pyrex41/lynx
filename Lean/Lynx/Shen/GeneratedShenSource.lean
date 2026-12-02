module


public import Lynx.Shen.GeneratedShenSyntax

namespace Lynx.Shen.GeneratedShenSyntax

/-- These strings are the exact rule files loaded by the diagnostic replay.
Their token identities with the syntax trees are checked in the Lean kernel. -/
@[expose] public def selfSource : String :=
  include_str "../../../Shen/shen/single_root_replay_self.shen"

@[expose] public def sendSource : String :=
  include_str "../../../Shen/shen/single_root_replay_send.shen"

@[expose] public def handleSource : String :=
  include_str "../../../Shen/shen/single_root_replay_handle.shen"

@[expose] public def returnSource : String :=
  include_str "../../../Shen/shen/single_root_replay_return.shen"

set_option maxHeartbeats 0


set_option maxRecDepth 100000 in
public theorem self_source_tokens : sourceMatches selfSource selfRule = true := by
  decide +kernel

set_option maxRecDepth 100000 in
public theorem send_source_tokens : sourceMatches sendSource sendRule = true := by
  decide +kernel

set_option maxRecDepth 100000 in
public theorem handle_source_tokens : sourceMatches handleSource handleRule = true := by
  decide +kernel

set_option maxRecDepth 100000 in
public theorem return_source_tokens : sourceMatches returnSource returnRule = true := by
  decide +kernel

/-- Source-gated execution checks the exact rule file before interpretation. -/
@[expose] public def runSource (source : String) (rule : Rule) (input : SValue) : Option SValue :=
  if sourceMatches source rule then run rule input else none

public theorem source_self (input : SValue) :
    runSource selfSource selfRule input = run selfRule input := by
  simp [runSource, self_source_tokens]

public theorem source_send (input : SValue) :
    runSource sendSource sendRule input = run sendRule input := by
  simp [runSource, send_source_tokens]

public theorem source_handle (input : SValue) :
    runSource handleSource handleRule input = run handleRule input := by
  simp [runSource, handle_source_tokens]

public theorem source_return (input : SValue) :
    runSource returnSource returnRule input = run returnRule input := by
  simp [runSource, return_source_tokens]

end Lynx.Shen.GeneratedShenSyntax
