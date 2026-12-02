import LynxTest.ProofAudit
import LynxTest.ShenSingleRootCore
import Lynx.Shen.SingleRootStartup

namespace LynxTest.ShenSingleRootStartup

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootVerdict
open Lynx.Shen.SingleRootStartup
open Lynx.Shen.SingleRootCore

private def goodResult (config : Lynx.Shen.ConcurrentMachine.Config) : Bool :=
  config.processes.all fun process => decide (process.status = .done (.atom "hello"))

private def program : Core :=
  .bind (.var 0) (.remote "Erlang.erlang" "self" [])
    (.bind .wildcard (.remote "Erlang.erlang" "send" [.var 0, .atom "hello"])
      (.receive (.atom "infinity") (.atom "hello") (.ret (.atom "true"))
        (.ret (.atom "hello")) (.ret (.atom "true"))))
private def code : List Instruction :=
  [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom "hello")),
    .receive "$receive" (.equals (.literal (.atom "hello"))), .returnValue (.literal (.atom "hello"))]

/-- The actual translated function satisfies the bounded oracle's verdict,
by scheduler refinement from fresh startup, not by a second runtime check. -/
theorem fixture_universal {dispatch : Lynx.Dispatcher} (inner : dispatch.inner ≠ none)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (Erlang.lynx_self_roundtrip.«run/0» dispatch) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) : outcome = .ok (.atom "hello") := by
  rw [LynxTest.ShenSingleRootCore.generated_result dispatch inner] at run
  obtain ⟨env, queue, mailbox, result, outcomeEq, good⟩ :=
    lowered_universal program code (translated "hello" "hello" "hello") rfl rfl 5 goodResult (by decide) run terminal
  have eq : result = .atom "hello" := by simpa [goodResult, reference] using good
  simpa [eq, term] using outcomeEq

/-- Different sent and selected atoms cannot turn a deadlocked source into a
successful bounded verdict. -/
example : check 5 (reference (.live [] [.self "$self",
    .send "$send" (.literal (.pid 0)) (.literal (.atom "other")),
    .receive "$receive" (.equals (.literal (.atom "hello"))),
    .returnValue (.literal (.atom "hello"))] [] [])) (fun _ => true) = false := by decide

end LynxTest.ShenSingleRootStartup

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootStartup
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootStartup
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootStartup.startup_forced
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootStartup.phase_terminal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootStartup.translated_terminal_reverse
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootStartup.translated_universal
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootStartup.lowered_universal
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootStartup.fixture_universal
