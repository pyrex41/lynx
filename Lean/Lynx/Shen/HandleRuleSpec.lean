module

public import Lynx.Shen.SingleRootSourceModel

/-! Typed first-order expressions for one queued-message delivery. Generated
Shen source and its execution semantics are separate from this interpreter. -/
namespace Lynx.Shen.HandleRuleSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation

/-- Select either the original queue or its tail after reading the head. -/
public inductive QueueExpr where
  | original | remaining
  deriving Repr, DecidableEq

/-- Build the next mailbox from its input, optionally appending the signal
message. The recursive form supports mutation and generation checks. -/
public inductive MailboxExpr where
  | input
  | appendMessage (tail : MailboxExpr)
  deriving Repr, DecidableEq

/-- An empty queue leaves no delivery transition. -/
public inductive EmptyPolicy where
  | wait
  deriving Repr, DecidableEq

public structure Plan where
  receiver : Nat
  source : Nat
  queue : QueueExpr
  mailbox : MailboxExpr
  empty : EmptyPolicy
  deriving Repr, DecidableEq

@[expose] public def evalQueue (original remaining : List Value) : QueueExpr → List Value
  | .original => original
  | .remaining => remaining

@[expose] public def evalMailbox (message : Value) (input : List Value) : MailboxExpr → List Value
  | .input => input
  | .appendMessage tail => evalMailbox message input tail ++ [message]

/-- Interpret a single queued delivery, or wait when the queue is empty. -/
@[expose] public def execute (plan : Plan) (env : Env) (code : List Instruction)
    (queue mailbox : List Value) : List (Event × LocalState) :=
  match queue with
  | [] => match plan.empty with | .wait => []
  | message :: remaining =>
    [(.handle plan.receiver plan.source message,
      .live env code (evalQueue queue remaining plan.queue) (evalMailbox message mailbox plan.mailbox))]

end Lynx.Shen.HandleRuleSpec
