module

public import Lynx.Shen.GeneratedShenSource

namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.BasicRootRuleSpec Lynx.Shen.SingleRootReplayGenerated

@[expose] public def valueEncoding : Value → SValue
  | .atom a => .list [.symbol "atom", .string a]
  | .integer n => .list [.symbol "integer", .integer n]
  | .pid n => .list [.symbol "pid", .integer (Int.ofNat n)]

@[expose] public def envEncoding (env : Env) : List SValue :=
  env.map fun (name, val) => .list [.string name, valueEncoding val]

@[expose] public def queueEncoding (queue : List Value) : List SValue :=
  queue.map fun val => .list [.symbol "signal", .integer 0, valueEncoding val]

@[expose] public def mailboxEncoding (mailbox : List Value) : List SValue :=
  mailbox.map valueEncoding

/-- Encode only the event/state forms admitted by the theorem below. -/
@[expose] public def branchEncoding (code : List Instruction → List SValue) : Event × LocalState → Option SValue
  | (.self pid, .live env rest queue mailbox) =>
    some (.list [.list [.symbol "transition", .list [.symbol "self", .integer (Int.ofNat pid)],
      .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        .list (envEncoding env), .list (code rest), .list (queueEncoding queue),
        .list (mailboxEncoding mailbox), .symbol "running"]]]]])
  | (.send source target value, .live env rest queue mailbox) =>
    some (.list [.list [.symbol "transition", .list [.symbol "send", .integer (Int.ofNat source),
      .integer (Int.ofNat target), valueEncoding value],
      .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        .list (envEncoding env), .list (code rest), .list (queueEncoding queue),
        .list (mailboxEncoding mailbox), .symbol "running"]]]]])
  | (.receive receiver value, .live env rest queue mailbox) =>
    some (.list [.list [.symbol "transition", .list [.symbol "receive", .integer (Int.ofNat receiver),
      valueEncoding value],
      .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        .list (envEncoding env), .list (code rest), .list (queueEncoding queue),
        .list (mailboxEncoding mailbox), .symbol "running"]]]]])
  | (.handle receiver source value, .live env rest queue mailbox) =>
    some (.list [.list [.symbol "transition", .list [.symbol "handle", .integer (Int.ofNat receiver),
      .integer (Int.ofNat source), valueEncoding value],
      .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        .list (envEncoding env), .list (code rest), .list (queueEncoding queue),
        .list (mailboxEncoding mailbox), .symbol "running"]]]]])
  | (.exit pid value, .stopped env queue mailbox result) =>
    some (.list [.list [.symbol "transition", .list [.symbol "exit", .integer (Int.ofNat pid), valueEncoding value],
      .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        .list (envEncoding env), .list [], .list (queueEncoding queue), .list (mailboxEncoding mailbox),
        .list [.symbol "done", valueEncoding result]]]]]])
  | _ => none

public theorem self_agrees_with_plan (env : Env) (name : String) (rest : List Instruction)
    (queue mailbox : List Value) (code : List Instruction → List SValue) :
    runSource selfSource selfRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list (envEncoding env),
        .list (.list [.symbol "self", .string name] :: code rest),
        .list (queueEncoding queue), .list (mailboxEncoding mailbox), .symbol "running"]]]) =
      branchEncoding code (executeSelf selfPlan env name rest queue mailbox) := by
  rw [source_self, run_self]
  rfl

public theorem send_agrees_with_plan (env : Env) (name message : String) (rest : List Instruction)
    (queue mailbox : List Value) (code : List Instruction → List SValue) :
    runSource sendSource sendRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list (envEncoding env),
        .list (.list [.symbol "send", .string name, .list [.symbol "literal", .list [.symbol "pid", .integer 0]],
          .list [.symbol "literal", .list [.symbol "atom", .string message]]] :: code rest),
        .list (queueEncoding queue), .list (mailboxEncoding mailbox), .symbol "running"]]]) =
      branchEncoding code (Lynx.Shen.SendRuleSpec.execute sendPlan env name message rest queue mailbox) := by
  rw [source_send, run_send]
  simp [branchEncoding, sendPlan, Lynx.Shen.SendRuleSpec.execute,
    Lynx.Shen.SendRuleSpec.evalEnvironment, Lynx.Shen.SendRuleSpec.evalQueue,
    envEncoding, queueEncoding, valueEncoding]

/-- Encode the empty or singleton transition list emitted by this rule. -/
@[expose] public def branchesEncoding (code : List Instruction → List SValue) :
    List (Event × LocalState) → Option SValue
  | [] => some (.list [])
  | [branch] => branchEncoding code branch
  | _ => none

public theorem handle_agrees_with_plan (env : Env) (rest : List Instruction)
    (queue mailbox : List Value) (code : List Instruction → List SValue) :
    runSource handleSource handleRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list (envEncoding env),
        .list (code rest), .list (queueEncoding queue), .list (mailboxEncoding mailbox),
        .symbol "running"]]]) =
      branchesEncoding code (Lynx.Shen.HandleRuleSpec.execute handlePlan env rest queue mailbox) := by
  rw [source_handle]
  cases queue with
  | nil =>
    simpa [queueEncoding, branchesEncoding, handlePlan, Lynx.Shen.HandleRuleSpec.execute] using
      handle_empty (envEncoding env) (code rest) (mailboxEncoding mailbox)
  | cons message remaining =>
    rw [show queueEncoding (message :: remaining) =
      .list [.symbol "signal", .integer 0, valueEncoding message] :: queueEncoding remaining by rfl]
    rw [run_handle]
    simp [branchesEncoding, branchEncoding, handlePlan, Lynx.Shen.HandleRuleSpec.execute,
      Lynx.Shen.HandleRuleSpec.evalQueue, Lynx.Shen.HandleRuleSpec.evalMailbox, mailboxEncoding]

public theorem return_agrees_with_plan (env : Env) (result : String)
    (queue mailbox : List Value) (code : List Instruction → List SValue) :
    runSource returnSource returnRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list (envEncoding env),
        .list [.list [.symbol "return", .list [.symbol "literal", .list [.symbol "atom", .string result]]]],
        .list (queueEncoding queue), .list (mailboxEncoding mailbox), .symbol "running"]]]) =
      branchEncoding code (executeReturn returnPlan env result queue mailbox) := by
  rw [source_return, run_return]
  rfl

end Lynx.Shen.GeneratedShenSyntax
