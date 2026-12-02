module

public import Lynx.Shen.SingleRootSourceModel

/-! Typed first-order expressions for the restricted selective receive. The
separate generator and Shen execution semantics are outside this interpreter. -/
namespace Lynx.Shen.ReceiveRuleSpec

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation

/-- The source scan can retain or discard earlier unmatched values; the
correct shared plan uses `.keep`. The other case supports mutation checks. -/
public inductive Scan where
  | keep | drop
  deriving Repr, DecidableEq

public inductive EnvironmentExpr where
  | input
  | bindSelected (tail : EnvironmentExpr)
  deriving Repr, DecidableEq

public inductive MailboxExpr where
  | original | remaining
  deriving Repr, DecidableEq

/-- The supported empty-mailbox behavior is to wait without a transition. -/
public inductive EmptyPolicy where
  | wait
  deriving Repr, DecidableEq

public structure Plan where
  receiver : Nat
  scan : Scan
  environment : EnvironmentExpr
  mailbox : MailboxExpr
  empty : EmptyPolicy
  deriving Repr, DecidableEq

@[expose] public def select (mode : Scan) (pattern : String) : List Value → Option (Value × List Value)
  | [] => none
  | value :: rest =>
    if value = .atom pattern then some (value, rest)
    else match mode with
      | .keep => (select mode pattern rest).map fun (chosen, remaining) => (chosen, value :: remaining)
      | .drop => select mode pattern rest

@[expose] public def evalEnvironment (name : String) (selected : Value) (input : Env) : EnvironmentExpr → Env
  | .input => input
  | .bindSelected tail => (name, selected) :: evalEnvironment name selected input tail

@[expose] public def evalMailbox (original remaining : List Value) : MailboxExpr → List Value
  | .original => original
  | .remaining => remaining

/-- Interpret both match and no-match cases, including the event and next
lexical environment and mailbox. -/
@[expose] public def execute (plan : Plan) (env : Env) (name pattern : String)
    (rest : List Instruction) (queue mailbox : List Value) : List (Event × LocalState) :=
  match select plan.scan pattern mailbox with
  | none => match plan.empty with | .wait => []
  | some (selected, remaining) =>
    [(.receive plan.receiver selected,
      .live (evalEnvironment name selected env plan.environment) rest queue
        (evalMailbox mailbox remaining plan.mailbox))]

/-- Keeping skipped messages agrees with the independently defined source scan. -/
public theorem select_keep_eq (pattern : String) (mailbox : List Value) :
    select .keep pattern mailbox = Lynx.Shen.SingleRootSourceModel.selectAtom pattern mailbox := by
  induction mailbox with
  | nil => rfl
  | cons value rest ih => simp only [select, Lynx.Shen.SingleRootSourceModel.selectAtom, ih]

end Lynx.Shen.ReceiveRuleSpec
