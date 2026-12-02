module

public import Lynx.Shen.SingleRootReplay

/-! Generated from Shen/tests/fixtures/self_roundtrip_replay.json. -/

namespace LynxTest.SelfRoundtripReplay
open Lynx.Shen.SingleRootReplay
@[expose] public def trace : List Choice := [⟨0, .self 0⟩, ⟨0, .send 0 0 (.atom "hello")⟩, ⟨0, .handle 0 0 (.atom "hello")⟩, ⟨0, .receive 0 (.atom "hello")⟩, ⟨0, .exit 0 (.atom "hello")⟩]
end LynxTest.SelfRoundtripReplay
