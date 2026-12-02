import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import Lynx.Shen.SingleRootReplay
import LynxTest.Fixtures.SelfRoundtripReplay

namespace LynxTest.ShenSingleRootReplay

open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootReplay

private def hello : Value := .atom "hello"
private def initial : LocalState := .live [] [.self "$self", .send "$send" (.literal (.pid 0))
  (.literal hello), .receive "$receive" (.equals (.literal hello)), .returnValue (.literal hello)] [] []
private def final : LocalState := .stopped [("$receive", hello), ("$send", hello), ("$self", .pid 0)] [] [] hello
private def trace : List Choice := LynxTest.SelfRoundtripReplay.trace

private theorem replayed : replay 5 initial trace = some final := by rfl

/-- The checked portable event choices imply a real generated program can
reach its expected outcome; Shen replay itself remains a separate audit. -/
theorem actual_fixture_reaches (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Lynx.reachable (Erlang.lynx_self_roundtrip.«run/0» dispatch) (.ok (.atom "hello")) := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner]
  exact accepts_reaches "hello" "hello" "hello" 5 trace hello (by decide)

example : accepts 5 initial trace (.atom "other") = false := by decide
example : accepts 5 initial (trace.take 4) hello = false := by decide
example : accepts 5 initial (trace ++ [⟨0, .exit 0 hello⟩]) hello = false := by decide
example : (replay 4 initial trace).isSome = false := by decide
example : (replay 5 initial [⟨1, .self 0⟩]).isSome = false := by decide
example : (replay 5 initial [⟨0, .exit 0 hello⟩]).isSome = false := by decide

end LynxTest.ShenSingleRootReplay

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootReplay
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootReplay
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReplay.replay_run
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReplay.replay_reaches
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootReplay.accepts_reaches
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootReplay.actual_fixture_reaches
