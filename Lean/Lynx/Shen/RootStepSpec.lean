module

public import Lynx.Shen.SingleRootReplayGenerated

/-! A finite first-order rule language for the decoded single-root scheduler.
Its interpreter is Lean code; the generated Shen implementation remains an
independent target whose operational semantics is not proved here. -/
namespace Lynx.Shen.RootStepSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSourceModel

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
  | .self, .live env (.self name :: rest) queue mailbox =>
    [Lynx.Shen.BasicRootRuleSpec.executeSelf SingleRootReplayGenerated.selfPlan env name rest queue mailbox]
  | .send, .live env (.send name (.literal (.pid 0)) (.literal (.atom message)) :: rest) queue mailbox =>
    [Lynx.Shen.SendRuleSpec.execute SingleRootReplayGenerated.sendPlan env name message rest queue mailbox]
  | .receive, .live env (.receive name (.equals (.literal (.atom pattern))) :: rest) queue mailbox =>
    Lynx.Shen.ReceiveRuleSpec.execute SingleRootReplayGenerated.receivePlan env name pattern rest queue mailbox
  | .returnValue, .live env [.returnValue (.literal (.atom result))] queue mailbox =>
    [Lynx.Shen.BasicRootRuleSpec.executeReturn SingleRootReplayGenerated.returnPlan env result queue mailbox]
  | .handle, .live env code queue mailbox =>
    Lynx.Shen.HandleRuleSpec.execute SingleRootReplayGenerated.handlePlan env code queue mailbox
  | _, _ => []

@[expose] public def run (rules : List Rule) (state : LocalState) : List (Event × LocalState) :=
  rules.flatMap fun rule => applyRule rule state

/-- The generated self plan reads and binds the root PID exactly as the
source model does, preserving the continuation and message state. -/
public theorem generated_self_eq (env : Env) (name : String) (rest : List Instruction)
    (queue mailbox : List Value) :
    [Lynx.Shen.BasicRootRuleSpec.executeSelf SingleRootReplayGenerated.selfPlan env name rest queue mailbox] =
      sourceOwn (.live env (.self name :: rest) queue mailbox) := by rfl

/-- The generated return plan preserves the source model's pending queue and
mailbox while reporting its literal result and terminating the root. -/
public theorem generated_return_eq (env : Env) (result : String) (queue mailbox : List Value) :
    [Lynx.Shen.BasicRootRuleSpec.executeReturn SingleRootReplayGenerated.returnPlan env result queue mailbox] =
      sourceOwn (.live env [.returnValue (.literal (.atom result))] queue mailbox) := by rfl

/-- The shared send AST yields exactly the source model's event, binding,
FIFO queue update and continuation for every scoped root state. -/
public theorem generated_send_eq (env : Env) (name message : String)
    (rest : List Instruction) (queue mailbox : List Value) :
    [Lynx.Shen.SendRuleSpec.execute SingleRootReplayGenerated.sendPlan env name message rest queue mailbox] =
      sourceOwn (.live env (.send name (.literal (.pid 0)) (.literal (.atom message)) :: rest) queue mailbox) := by
  rfl

/-- The generated selective-receive AST agrees with the source model for all
mailboxes, including waiting and retaining skipped messages. -/
public theorem generated_receive_eq (env : Env) (name pattern : String)
    (rest : List Instruction) (queue mailbox : List Value) :
    Lynx.Shen.ReceiveRuleSpec.execute SingleRootReplayGenerated.receivePlan env name pattern rest queue mailbox =
      sourceOwn (.live env (.receive name (.equals (.literal (.atom pattern))) :: rest) queue mailbox) := by
  simp [Lynx.Shen.ReceiveRuleSpec.execute, SingleRootReplayGenerated.receivePlan,
    Lynx.Shen.ReceiveRuleSpec.select_keep_eq, sourceOwn]
  cases Lynx.Shen.SingleRootSourceModel.selectAtom pattern mailbox with
  | none => rfl
  | some pair => rcases pair with ⟨selected, remaining⟩; rfl

/-- A missing match is a wait, never a fabricated successful transition. -/
public theorem generated_receive_wait (env : Env) (name pattern : String)
    (rest : List Instruction) (queue mailbox : List Value)
    (missing : selectAtom pattern mailbox = none) :
    Lynx.Shen.ReceiveRuleSpec.execute SingleRootReplayGenerated.receivePlan env name pattern rest queue mailbox = [] := by
  rw [generated_receive_eq]
  simp [sourceOwn, missing]

/-- The generated handle plan preserves FIFO queue and mailbox behavior for
all scoped root states, including an empty queue. -/
public theorem generated_handle_eq (env : Env) (code : List Instruction) (queue mailbox : List Value) :
    Lynx.Shen.HandleRuleSpec.execute SingleRootReplayGenerated.handlePlan env code queue mailbox =
      sourceHandle (.live env code queue mailbox) := by
  cases queue <;> rfl

/-- No queued signal means there is no generated delivery step. -/
public theorem generated_handle_wait (env : Env) (code : List Instruction) (mailbox : List Value) :
    Lynx.Shen.HandleRuleSpec.execute SingleRootReplayGenerated.handlePlan env code [] mailbox = [] := by rfl

/-- For the declared ordered rule program, the first-order interpreter emits
exactly the source model's ordered choices on all admitted live states. -/
public theorem canonical_eq (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) :
    run [.self, .send, .receive, .returnValue, .handle] (.live env code queue mailbox) =
      sourceSteps (.live env code queue mailbox) := by
  cases valid <;> simp [run, applyRule, sourceSteps, generated_handle_eq, generated_receive_eq, generated_self_eq, generated_return_eq, sourceOwn, SingleRootReplayGenerated.sendPlan,
    Lynx.Shen.SendRuleSpec.execute, Lynx.Shen.SendRuleSpec.evalEnvironment, Lynx.Shen.SendRuleSpec.evalQueue]

/-- A stopped root has no source-model transitions. -/
public theorem canonical_stopped (env : Env) (queue mailbox : List Value) (value : Value) :
    run [.self, .send, .receive, .returnValue, .handle] (.stopped env queue mailbox value) =
      sourceSteps (.stopped env queue mailbox value) := by
  simp [run, applyRule, sourceSteps, sourceOwn, sourceHandle]

end Lynx.Shen.RootStepSpec
