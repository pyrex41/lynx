module

public import Lynx.Shen.GeneratedShenTyped
public import Lynx.Shen.GeneratedReceiveProof

namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplayGenerated

/-- The interpreted equality agrees with typed atom equality, including other
value constructors. -/
public theorem equalAtom_encoding (value : Value) (pattern : String) :
    equalAtom (valueEncoding value) (.list [.symbol "atom", .string pattern]) =
      (value == .atom pattern) := by
  cases value <;> simp [equalAtom, valueEncoding, Lynx.Shen.ConcurrentMachine.value_beq_atom]

public theorem selectValue_encoding (pattern : String) (mailbox : List Value) :
    selectValue (.list [.symbol "atom", .string pattern]) (mailboxEncoding mailbox) =
      (Lynx.Shen.ReceiveRuleSpec.select .keep pattern mailbox).map
        (fun (selected, remaining) => (valueEncoding selected, mailboxEncoding remaining)) := by
  induction mailbox with
  | nil => rfl
  | cons value rest ih =>
    simp only [mailboxEncoding] at ih
    cases hs : Lynx.Shen.ReceiveRuleSpec.select .keep pattern rest with
    | none =>
      cases value <;> simp [mailboxEncoding, selectValue, equalAtom, valueEncoding,
        Lynx.Shen.ReceiveRuleSpec.select, ih, hs]
    | some pair =>
      rcases pair with ⟨selected, remaining⟩
      cases value <;> simp [mailboxEncoding, selectValue, equalAtom, valueEncoding,
        Lynx.Shen.ReceiveRuleSpec.select, ih, hs] <;> split <;> simp_all [valueEncoding]

/-- Gate the modeled call on all four actual loaded source files. -/
@[expose] public def runReceiveSource (fuel : Nat) (state : SValue) : Option SValue :=
  if procedureSourceMatches selectSource selectProcedure &&
     procedureSourceMatches keepSource keepProcedure &&
     procedureSourceMatches receivedSource receivedProcedure &&
     procedureSourceMatches receiveSource receiveProcedure then
    callReceive fuel "crg.root-receive" [state]
  else none

/-- The complete generated receive program agrees with the typed plan,
including waiting and the first matching message, at a sufficient fuel bound. -/
public theorem receive_agrees_with_plan (env : Env) (name pattern : String) (rest : List Instruction)
    (queue mailbox : List Value) (code : List Instruction → List SValue) :
    runReceiveSource (4 * mailbox.length + 28)
      (.list [.symbol "configuration", .integer 1,
        .list [.list [.symbol "process", .integer 0, .list (envEncoding env),
          .list (.list [.symbol "receive", .string name,
            .list [.symbol "equals", .list [.symbol "literal", .list [.symbol "atom", .string pattern]]]] :: code rest),
          .list (queueEncoding queue), .list (mailboxEncoding mailbox), .symbol "running"]]]) =
      branchesEncoding code (Lynx.Shen.ReceiveRuleSpec.execute receivePlan env name pattern rest queue mailbox) := by
  simp only [runReceiveSource, select_source_tokens, keep_source_tokens,
    received_source_tokens, receive_source_tokens, Bool.true_and, ↓reduceIte]
  rw [show 4 * mailbox.length + 28 = (4 * mailbox.length + 8) + 20 by omega]
  rw [receive_calls_select]
  rw [show 4 * mailbox.length + 8 + 17 = 4 * (mailboxEncoding mailbox).length + 17 + 8 by
    simp [mailboxEncoding]]
  rw [select_correct, selectValue_encoding]
  cases hs : Lynx.Shen.ReceiveRuleSpec.select .keep pattern mailbox with
  | none =>
    simp only [Option.map_none, selectedEncoding, Option.bind_some]
    rw [show 4 * mailbox.length + 8 + 18 = (4 * mailbox.length + 24) + 2 by omega]
    rw [received_none]
    simp [branchesEncoding, receivePlan, Lynx.Shen.ReceiveRuleSpec.execute, hs]
  | some pair =>
    rcases pair with ⟨selected, remaining⟩
    simp only [Option.map_some, selectedEncoding, Option.bind_some]
    rw [show 4 * mailbox.length + 8 + 18 = (4 * mailbox.length + 11) + 15 by omega]
    rw [received_selected]
    simp [branchesEncoding, branchEncoding, receivePlan, Lynx.Shen.ReceiveRuleSpec.execute,
      Lynx.Shen.ReceiveRuleSpec.evalEnvironment, Lynx.Shen.ReceiveRuleSpec.evalMailbox,
      envEncoding, hs]

end Lynx.Shen.GeneratedShenSyntax
