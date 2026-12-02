import LynxTest.ProofAudit
import LynxTest.Fixtures.SelfRoundtrip
import Lynx.Shen.SingleRootCore

namespace LynxTest.ShenSingleRootCore

open Lynx.Shen.SingleRootCore
open Lynx.Shen.ConcurrentMachine

private def program : Core :=
  .bind (.var 0) (.remote "Erlang.erlang" "self" [])
    (.bind .wildcard (.remote "Erlang.erlang" "send" [.var 0, .atom "hello"])
      (.receive (.atom "infinity") (.atom "hello") (.ret (.atom "true"))
        (.ret (.atom "hello")) (.ret (.atom "true"))))

example : lower program = some
    [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom "hello")),
      .receive "$receive" (.equals (.literal (.atom "hello"))), .returnValue (.literal (.atom "hello"))] := by rfl

example : recognize (.bind (.var 0) (.remote "Erlang.erlang" "self" [])
    (.bind .wildcard (.remote "Erlang.erlang" "send" [.var 1, .atom "hello"])
      (.receive (.atom "infinity") (.atom "hello") (.ret (.atom "true"))
        (.ret (.atom "hello")) (.ret (.atom "true"))))) = none := by rfl

/-- Reject timeout and guard forms outside the checked grammar. -/
example : recognize (.bind (.var 0) (.remote "Erlang.erlang" "self" [])
    (.bind .wildcard (.remote "Erlang.erlang" "send" [.var 0, .atom "hello"])
      (.receive (.atom "zero") (.atom "hello") (.ret (.atom "true"))
        (.ret (.atom "hello")) (.ret (.atom "true"))))) = none := by rfl
example : recognize (.bind (.var 0) (.remote "Erlang.erlang" "self" [])
    (.bind .wildcard (.remote "Erlang.erlang" "send" [.var 0, .atom "hello"])
      (.receive (.atom "infinity") (.atom "hello") (.ret (.atom "false"))
        (.ret (.atom "hello")) (.ret (.atom "true"))))) = none := by rfl

/-- The lowered reference program has a complete bounded verdict. -/
example : (match lower program with
  | some code => Lynx.Shen.SingleRootVerdict.check 5
      (Lynx.Shen.SingleRootSimulation.reference (.live [] code [] [])) (fun _ => true)
  | none => false) = true := by decide

/-- The independently generated Lean artifact has precisely the denotation
recognized above, when the dispatcher has sufficient depth. -/
theorem generated_result (dispatch : Lynx.Dispatcher) (inner : dispatch.inner ≠ none) :
    Erlang.lynx_self_roundtrip.«run/0» dispatch = translated "hello" "hello" "hello" := by
  cases dispatch with
  | mk pure call resolve depth =>
    cases depth with
    | none => simp at inner
    | some next =>
      simp [Erlang.lynx_self_roundtrip.«run/0», Erlang.erlang.«self/0», Erlang.erlang.«send/2»,
        Lynx.Result.receiveWith, Lynx.ReceiveTimeout.ofTerm, Lynx.Result.bind, translated, get, getThe, MonadStateOf.get, Bind.bind] 
      funext env
      congr 2
      funext env message
      cases message with
      | atom name => by_cases h : name = "hello" <;> simp [h]
      | _ => rfl

private def accepted : Lynx.Outcome Lynx.Term → Bool
  | .ok (.atom "hello") => true
  | _ => false

/-- Independently exercise the actual translated Result, including bootstrap
and the receive, without enabling Shen certificate acceptance. -/
theorem translated_check : Lynx.Concurrent.checkFrom accepted 10
    (.start {} (translated "hello" "hello" "hello") (fun _ _ => 0)) = true := by
  decide

/-- The translated artifact has the actual Lynx outcome for every terminal
run. This independent model check does not assert that Shen is refined. -/
theorem translated_actual {dispatch : Lynx.Dispatcher} (inner : dispatch.inner ≠ none)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Lynx.Concurrent.Run (.start {} (Erlang.lynx_self_roundtrip.«run/0» dispatch)
      (fun _ _ => 0)) events last) (terminal : Lynx.Concurrent.Terminal last outcome) :
    outcome = .ok (.atom "hello") := by
  rw [generated_result dispatch inner] at run
  have good := Lynx.Concurrent.checkFrom_sound translated_check run terminal
  cases outcome with
  | ok value =>
    cases value with
    | atom name =>
      by_cases h : name = "hello"
      · simp [h]
      · simp [accepted, h] at good
    | _ => simp [accepted] at good
  | error exception => simp [accepted] at good
  | deadlock => simp [accepted] at good

end LynxTest.ShenSingleRootCore

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.SingleRootCore
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSingleRootCore
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCore.lower_safe
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCore.selector_agrees
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.SingleRootCore.root_prefix
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootCore.generated_result
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenSingleRootCore.translated_actual
