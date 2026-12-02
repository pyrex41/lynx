module

public import Lynx.Shen.SingleRootSourceModel

/-! Typed first-order expressions for the single-root send transformation.
Shen source generation and execution are outside this interpreter's proof. -/
namespace Lynx.Shen.SendRuleSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation

public inductive EnvironmentExpr where
  | input
  | bindMessage (tail : EnvironmentExpr)
  deriving Repr, DecidableEq

public inductive QueueExpr where
  | input
  | appendMessage (tail : QueueExpr)
  deriving Repr, DecidableEq

public structure Plan where
  source : Nat
  target : Nat
  environment : EnvironmentExpr
  queue : QueueExpr
  deriving Repr, DecidableEq

@[expose] public def evalEnvironment (name message : String) (input : Env) : EnvironmentExpr → Env
  | .input => input
  | .bindMessage tail => (name, .atom message) :: evalEnvironment name message input tail

@[expose] public def evalQueue (message : String) (input : List Value) : QueueExpr → List Value
  | .input => input
  | .appendMessage tail => evalQueue message input tail ++ [.atom message]

/-- Interpret the event and entire next local state of the send rule. -/
@[expose] public def execute (plan : Plan) (env : Env) (name message : String)
    (rest : List Instruction) (queue mailbox : List Value) : Event × LocalState :=
  (.send plan.source plan.target (.atom message),
    .live (evalEnvironment name message env plan.environment) rest
      (evalQueue message queue plan.queue) mailbox)

end Lynx.Shen.SendRuleSpec

namespace Lynx.Shen.RootStepSpec
/-- Instruction rules in their observable order. -/
public inductive Rule where
  | self | send | receive | returnValue | handle
  deriving Repr, DecidableEq
end Lynx.Shen.RootStepSpec
