import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import LynxTest.Fixtures.SelfRoundtripJson
import Lynx.Shen.SingleRootJson

namespace LynxTest.ShenSingleRootJson

open Lean Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootVerdict Lynx.Shen.SingleRootJson

private def goodResult (config : Lynx.Shen.ConcurrentMachine.Config) : Bool :=
  config.processes.all fun process => decide (process.status = .done (.atom "hello"))

/-- Kernel computation checks decoding, the returned source shape, and the
bounded verdict over exactly the instructions returned by the decoder. -/
private def fixtureCheck (request : Json) : Bool :=
  match decode request "Erlang.lynx_self_roundtrip" "run" with
  | none => false
  | some (core, code) =>
    decide (recognize core = some ("hello", "hello", "hello")) &&
      check 5 (reference (.live [] code [] [])) goodResult

theorem fixture_checked : fixtureCheck LynxTest.SelfRoundtripJson.fixture = true := by decide +kernel

example : (decode LynxTest.SelfRoundtripJson.fixture "Erlang.other" "run").isSome = false := by decide +kernel
example : (decode LynxTest.SelfRoundtripJson.fixture "Erlang.lynx_self_roundtrip" "other").isSome = false := by decide +kernel

example : (decode LynxTest.SelfRoundtripJson.badBinder "Erlang.lynx_self_roundtrip" "run").isSome = false := by decide +kernel
example : (decode LynxTest.SelfRoundtripJson.badPurity "Erlang.lynx_self_roundtrip" "run").isSome = false := by decide +kernel
example : (decode LynxTest.SelfRoundtripJson.badGuard "Erlang.lynx_self_roundtrip" "run").isSome = false := by decide +kernel
example : (decode LynxTest.SelfRoundtripJson.badCases "Erlang.lynx_self_roundtrip" "run").isSome = false := by decide +kernel
example : (decode LynxTest.SelfRoundtripJson.badField "Erlang.lynx_self_roundtrip" "run").isSome = false := by decide +kernel

/-- The decoded JSON AST, checked lowering and bounded verdict prove every
terminal run of the actual generated fixture returns `hello`. -/
theorem fixture_universal {dispatch : Lynx.Dispatcher} (inner : dispatch.inner ≠ none)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (Erlang.lynx_self_roundtrip.«run/0» dispatch) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) : outcome = .ok (.atom "hello") := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner] at run
  have checked := fixture_checked
  unfold fixtureCheck at checked
  cases resultEq : decode LynxTest.SelfRoundtripJson.fixture "Erlang.lynx_self_roundtrip" "run" with
  | none => simp [resultEq] at checked
  | some pair =>
    rcases pair with ⟨core, code⟩
    simp only [resultEq, Bool.and_eq_true, decide_eq_true_eq] at checked
    have denoted : denote core = some (translated "hello" "hello" "hello") := by
      simp [denote, checked.1]
    obtain ⟨env, queue, mailbox, result, outcomeEq, good⟩ :=
      decoded_universal resultEq (translated "hello" "hello" "hello") denoted 5 goodResult checked.2 run terminal
    have eq : result = .atom "hello" := by simpa [goodResult, reference] using good
    simpa [eq, term] using outcomeEq

end LynxTest.ShenSingleRootJson

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootJson
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootJson
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootJson.decode_lower
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootJson.decoded_universal
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootJson.fixture_checked
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootJson.fixture_universal
