module

public import Lynx.Shen.SingleRootSourceModel

/-! Typed first-order self and return transformations for the closed root
fragment. Generated target code and Shen execution are separate obligations. -/
namespace Lynx.Shen.BasicRootRuleSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation

public inductive SelfEnvironment where
  | input
  | bindPid (tail : SelfEnvironment)
  deriving Repr, DecidableEq

public structure SelfPlan where
  process : Nat
  pid : Nat
  environment : SelfEnvironment
  deriving Repr, DecidableEq

@[expose] public def selfEnvironment (name : String) (pid : Nat) (env : Env) : SelfEnvironment → Env
  | .input => env
  | .bindPid tail => (name, .pid pid) :: selfEnvironment name pid env tail

@[expose] public def executeSelf (plan : SelfPlan) (env : Env) (name : String)
    (rest : List Instruction) (queue mailbox : List Value) : Event × LocalState :=
  (.self plan.process, .live (selfEnvironment name plan.pid env plan.environment) rest queue mailbox)

public inductive ReturnEnvironment where
  | input
  | bindResult (name : String) (tail : ReturnEnvironment)
  deriving Repr, DecidableEq

public inductive ReturnQueue where
  | input | empty
  deriving Repr, DecidableEq

public inductive ReturnMailbox where
  | input | empty
  deriving Repr, DecidableEq

public inductive ReturnValue where
  | input
  | atom (name : String)
  deriving Repr, DecidableEq

public structure ReturnPlan where
  process : Nat
  environment : ReturnEnvironment
  queue : ReturnQueue
  mailbox : ReturnMailbox
  value : ReturnValue
  deriving Repr, DecidableEq

@[expose] public def returnEnvironment (result : String) (env : Env) : ReturnEnvironment → Env
  | .input => env
  | .bindResult name tail => (name, .atom result) :: returnEnvironment result env tail

@[expose] public def returnQueue (queue : List Value) : ReturnQueue → List Value
  | .input => queue
  | .empty => []

@[expose] public def returnMailbox (mailbox : List Value) : ReturnMailbox → List Value
  | .input => mailbox
  | .empty => []

@[expose] public def returnValue (result : String) : ReturnValue → Value
  | .input => .atom result
  | .atom name => .atom name

/-- Return terminates the source root; the plan controls the observed exit
value and the environment, pending queue and mailbox retained in diagnostics. -/
@[expose] public def executeReturn (plan : ReturnPlan) (env : Env) (result : String)
    (queue mailbox : List Value) : Event × LocalState :=
  let value := returnValue result plan.value
  (.exit plan.process value, .stopped (returnEnvironment result env plan.environment)
    (returnQueue queue plan.queue) (returnMailbox mailbox plan.mailbox) value)

end Lynx.Shen.BasicRootRuleSpec
