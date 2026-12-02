module

public import Lynx.Shen.SingleRootSourceModel

/-! A finite first-order rule language for the decoded single-root scheduler.
Its interpreter is Lean code; the generated Shen implementation remains an
independent target whose operational semantics is not proved here. -/
namespace Lynx.Shen.RootStepSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSourceModel

public inductive Rule where
  | self | send | receive | returnValue | handle
  deriving Repr, DecidableEq

/-- A program shape emitted by the restricted JSON decoder. -/
public inductive LiteralCode : List Instruction → Prop where
  | returnValue (result : String) : LiteralCode [.returnValue (.literal (.atom result))]
  | self (name rest) : LiteralCode rest → LiteralCode (.self name :: rest)
  | send (name message rest) : LiteralCode rest →
      LiteralCode (.send name (.literal (.pid 0)) (.literal (.atom message)) :: rest)
  | receive (name pattern rest) : LiteralCode rest →
      LiteralCode (.receive name (.equals (.literal (.atom pattern))) :: rest)

/-- Rule applicability is syntactic; the established source model provides
lookup, selection, return and FIFO state transformations. -/
@[expose] public def applyRule (rule : Rule) (state : LocalState) : List (Event × LocalState) :=
  match rule, state with
  | .self, .live _ (.self _ :: _) _ _ => sourceOwn state
  | .send, .live _ (.send _ (.literal (.pid 0)) (.literal (.atom _)) :: _) _ _ => sourceOwn state
  | .receive, .live _ (.receive _ (.equals (.literal (.atom _))) :: _) _ _ => sourceOwn state
  | .returnValue, .live _ [.returnValue (.literal (.atom _))] _ _ => sourceOwn state
  | .handle, _ => sourceHandle state
  | _, _ => []

@[expose] public def run (rules : List Rule) (state : LocalState) : List (Event × LocalState) :=
  rules.flatMap fun rule => applyRule rule state

/-- For the declared ordered rule program, the first-order interpreter emits
exactly the source model's ordered choices on all admitted live states. -/
public theorem canonical_eq (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) :
    run [.self, .send, .receive, .returnValue, .handle] (.live env code queue mailbox) =
      sourceSteps (.live env code queue mailbox) := by
  cases valid <;> simp [run, applyRule, sourceSteps]

/-- A stopped root has no source-model transitions. -/
public theorem canonical_stopped (env : Env) (queue mailbox : List Value) (value : Value) :
    run [.self, .send, .receive, .returnValue, .handle] (.stopped env queue mailbox value) =
      sourceSteps (.stopped env queue mailbox value) := by
  simp [run, applyRule, sourceSteps, sourceOwn, sourceHandle]

end Lynx.Shen.RootStepSpec
