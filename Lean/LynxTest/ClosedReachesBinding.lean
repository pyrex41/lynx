import LynxTest.ProofAudit
import LynxTest.Fixtures.ClosedTrueJson
import LynxTest.Fixtures.SelfRoundtripJson
import Lynx.Shen.ClosedReachesBinding

namespace LynxTest.ClosedReachesBinding
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReplay
open Lynx.Shen.ClosedReachesBinding

private def trace : List Choice :=
  [⟨0, .self 0⟩, ⟨0, .send 0 0 (.atom "true")⟩,
   ⟨0, .handle 0 0 (.atom "true")⟩, ⟨0, .receive 0 (.atom "true")⟩,
   ⟨0, .exit 0 (.atom "true")⟩]

private def request : Request :=
  ⟨LynxTest.ClosedTrueJson.fixture, "Erlang.lynx_self_roundtrip", "run",
   "Erlang.lynx_self_roundtrip.laws", "law",
   "Erlang.lynx_self_roundtrip.laws", "law", 0, trace⟩

theorem accepted : accepts request = true := by decide +kernel
example : accepts {request with certificateName := "other"} = false := by decide +kernel
example : accepts {request with certificateArity := 1} = false := by decide +kernel
example : accepts {request with trace := []} = false := by decide +kernel
example : accepts {request with source := LynxTest.SelfRoundtripJson.fixture} = false := by decide +kernel

/-- This test fixture is a JSON mutation; it does not claim to be the result
of translating an Erlang helper. The theorem nevertheless exercises the real
decoder, denotation and replay wrapper end to end. -/
theorem decoded_reaches :
    Lynx.reachable (translated "true" "true" "true") (.ok (.atom "true")) := by
  have checked := accepted
  unfold Lynx.Shen.ClosedReachesBinding.accepts at checked
  cases decoded : Lynx.Shen.SingleRootJson.decode request.source request.sourceModule request.helperName with
  | none => simp [decoded] at checked
  | some pair =>
    rcases pair with ⟨core, code⟩
    have recognized : recognize core = some ("true", "true", "true") := by
      have h : (match Lynx.Shen.SingleRootJson.decode request.source request.sourceModule request.helperName with
        | none => false
        | some (core, _) => decide (recognize core = some ("true", "true", "true"))) = true := by
          decide +kernel
      simpa [decoded] using h
    have denoted : denote core = some (translated "true" "true" "true") := by
      simp [denote, recognized]
    exact sound request core code decoded _ denoted accepted

end LynxTest.ClosedReachesBinding

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ClosedReachesBinding
  LynxTest.ProofAudit.checkModule `LynxTest.ClosedReachesBinding
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ClosedReachesBinding.sound
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ClosedReachesBinding.decoded_reaches
