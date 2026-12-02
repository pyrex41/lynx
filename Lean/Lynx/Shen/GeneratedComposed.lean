module

public import Lynx.Shen.GeneratedDispatch
public import Lynx.Shen.GeneratedRootReplay

/-! Composition of the source-gated rule bodies for the closed literal-code
fragment. This model does not establish the Shen reader/JIT or JSON decoding. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

@[expose] public def instructionEncoding : Instruction → SValue
  | .self name => .list [.symbol "self", .string name]
  | .send name (.literal (.pid 0)) (.literal (.atom message)) =>
    .list [.symbol "send", .string name, .list [.symbol "literal", .list [.symbol "pid", .integer 0]],
      .list [.symbol "literal", .list [.symbol "atom", .string message]]]
  | .receive name (.equals (.literal (.atom pattern))) =>
    .list [.symbol "receive", .string name, .list [.symbol "equals",
      .list [.symbol "literal", .list [.symbol "atom", .string pattern]]]]
  | .returnValue (.literal (.atom result)) =>
    .list [.symbol "return", .list [.symbol "literal", .list [.symbol "atom", .string result]]]
  | _ => .symbol "unsupported"

@[expose] public def codeEncoding (code : List Instruction) : List SValue := code.map instructionEncoding

@[expose] public def liveEncoding (env : Env) (code : List Instruction) (queue mailbox : List Value) : SValue :=
  .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
    .list (envEncoding env), .list (codeEncoding code), .list (queueEncoding queue),
    .list (mailboxEncoding mailbox), .symbol "running"]]]

@[expose] public def modeledCall (fuel : Nat) (name : String) (state : SValue) : Option SValue :=
  if name = "crg.root-self" then runSource selfSource selfRule state
  else if name = "crg.root-send" then runSource sendSource sendRule state
  else if name = "crg.root-receive" then runReceiveSource fuel state
  else if name = "crg.root-return" then runSource returnSource returnRule state
  else if name = "crg.root-handle" then runSource handleSource handleRule state
  else none

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000


/-- Source-checked self callback agrees with the corresponding typed rule for
all code shapes in the literal fragment. -/
public theorem self_callback (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (fuel : Nat) :
    modeledCall fuel "crg.root-self" (liveEncoding env code queue mailbox) =
      branchesEncoding codeEncoding (applyRule .self (.live env code queue mailbox)) := by
  simp only [modeledCall, ↓reduceIte, source_self]
  cases valid <;>
    simp [liveEncoding, codeEncoding, instructionEncoding,
      run, selfRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList,
      applyRule, branchesEncoding, branchEncoding, SingleRootReplayGenerated.selfPlan,
      Lynx.Shen.BasicRootRuleSpec.executeSelf, Lynx.Shen.BasicRootRuleSpec.selfEnvironment, envEncoding, valueEncoding]

public theorem send_callback (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (fuel : Nat) :
    modeledCall fuel "crg.root-send" (liveEncoding env code queue mailbox) =
      branchesEncoding codeEncoding (applyRule .send (.live env code queue mailbox)) := by
  simp only [modeledCall, ↓reduceIte, source_send]
  cases valid <;>
    simp [liveEncoding, codeEncoding, instructionEncoding,
      run, sendRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList,
      applyRule, branchesEncoding, branchEncoding, SingleRootReplayGenerated.sendPlan,
      Lynx.Shen.SendRuleSpec.execute, Lynx.Shen.SendRuleSpec.evalEnvironment,
      Lynx.Shen.SendRuleSpec.evalQueue, envEncoding, valueEncoding, queueEncoding]

public theorem return_callback (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (fuel : Nat) :
    modeledCall fuel "crg.root-return" (liveEncoding env code queue mailbox) =
      branchesEncoding codeEncoding (applyRule .returnValue (.live env code queue mailbox)) := by
  simp only [modeledCall, ↓reduceIte, source_return]
  cases valid <;>
    simp [liveEncoding, codeEncoding, instructionEncoding,
      run, returnRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList,
      applyRule, branchesEncoding, branchEncoding, SingleRootReplayGenerated.returnPlan,
      Lynx.Shen.BasicRootRuleSpec.executeReturn, Lynx.Shen.BasicRootRuleSpec.returnEnvironment,
      Lynx.Shen.BasicRootRuleSpec.returnValue, Lynx.Shen.BasicRootRuleSpec.returnQueue,
      Lynx.Shen.BasicRootRuleSpec.returnMailbox, envEncoding, valueEncoding]

public theorem handle_callback (env : Env) (code : List Instruction)
    (queue mailbox : List Value) (fuel : Nat) :
    modeledCall fuel "crg.root-handle" (liveEncoding env code queue mailbox) =
      branchesEncoding codeEncoding (applyRule .handle (.live env code queue mailbox)) := by
  simpa [modeledCall, liveEncoding, applyRule] using
    handle_agrees_with_plan env code queue mailbox codeEncoding


private theorem receive_mismatch (fuel : Nat) (state : SValue)
    (h : chooseClause receiveProcedure.clauses [state] = some (.list [], [])) :
    callReceive (fuel + 2) "crg.root-receive" [state] = some (.list []) := by
  simp only [callReceive]
  change (chooseClause receiveProcedure.clauses [state]).bind (fun (body, bindings) =>
    evalReceive (fuel + 1) body bindings) = some (.list [])
  rw [h]
  rfl

public theorem receive_callback (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) :
    modeledCall (4 * mailbox.length + 28) "crg.root-receive" (liveEncoding env code queue mailbox) =
      branchesEncoding codeEncoding (applyRule .receive (.live env code queue mailbox)) := by
  simp only [modeledCall, ↓reduceIte, runReceiveSource, select_source_tokens, keep_source_tokens,
    received_source_tokens, receive_source_tokens, Bool.true_and]
  cases valid with
  | receive name pattern rest valid =>
    have h := receive_agrees_with_plan env name pattern rest queue mailbox codeEncoding
    rw [runReceiveSource, select_source_tokens, keep_source_tokens, received_source_tokens,
      receive_source_tokens] at h
    simp only [Bool.true_and, ↓reduceIte] at h
    simpa [liveEncoding, codeEncoding, instructionEncoding, applyRule] using h
  | returnValue result =>
    rw [show 4 * mailbox.length + 28 = (4 * mailbox.length + 26) + 2 by omega]
    apply receive_mismatch
    simp [liveEncoding, codeEncoding, instructionEncoding, receiveProcedure, chooseClause,
      matchArguments, matchPattern, matchList, matchPrefix, bind, lookup, applyRule, branchesEncoding]
  | self name rest valid =>
    rw [show 4 * mailbox.length + 28 = (4 * mailbox.length + 26) + 2 by omega]
    apply receive_mismatch
    simp [liveEncoding, codeEncoding, instructionEncoding, receiveProcedure, chooseClause,
      matchArguments, matchPattern, matchList, matchPrefix, bind, lookup, applyRule, branchesEncoding]
  | send name message rest valid =>
    rw [show 4 * mailbox.length + 28 = (4 * mailbox.length + 26) + 2 by omega]
    apply receive_mismatch
    simp [liveEncoding, codeEncoding, instructionEncoding, receiveProcedure, chooseClause,
      matchArguments, matchPattern, matchList, matchPrefix, bind, lookup, applyRule, branchesEncoding]

/-- A typed transition has a concrete single-element Shen encoding. -/
@[expose] public def encodeOne (code : List Instruction → List SValue) (branch : Event × LocalState) : Option SValue :=
  match branchEncoding code branch with
  | some (.list [value]) => some value
  | _ => none

@[expose] public def encodeMany (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) : Option (List SValue) :=
  branches.mapM (encodeOne code)

public theorem branchesEncoding_to_many (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) (values : List SValue)
    (h : branchesEncoding code branches = some (.list values)) :
    encodeMany code branches = some values := by
  cases branches with
  | nil =>
    simp [branchesEncoding] at h
    simp [encodeMany, h]
  | cons branch tail =>
    cases tail with
    | cons next rest => simp [branchesEncoding] at h
    | nil =>
      simp only [branchesEncoding] at h
      rcases branch with ⟨event, state⟩
      cases event <;> cases state <;>
        simp_all [branchEncoding, encodeMany, encodeOne] <;> subst values <;> rfl

private theorem receive_encoding_exists (env : Env) (name pattern : String) (rest : List Instruction)
    (queue mailbox : List Value) :
    ∃ values, branchesEncoding codeEncoding
      (Lynx.Shen.ReceiveRuleSpec.execute receivePlan env name pattern rest queue mailbox) = some (.list values) := by
  unfold Lynx.Shen.ReceiveRuleSpec.execute
  cases h : Lynx.Shen.ReceiveRuleSpec.select receivePlan.scan pattern mailbox with
  | none => simp [receivePlan, branchesEncoding] at *
  | some pair =>
    rcases pair with ⟨selected, remaining⟩
    simp [receivePlan, branchesEncoding, branchEncoding, Lynx.Shen.ReceiveRuleSpec.evalEnvironment,
      Lynx.Shen.ReceiveRuleSpec.evalMailbox] at *

public theorem rule_encoding_exists (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (rule : Lynx.Shen.RootStepSpec.Rule) :
    ∃ values, branchesEncoding codeEncoding (applyRule rule (.live env code queue mailbox)) = some (.list values) := by
  cases rule <;> cases valid <;> (try exact receive_encoding_exists _ _ _ _ _ _) <;>
    simp [applyRule, branchesEncoding, branchEncoding, SingleRootReplayGenerated.selfPlan,
      SingleRootReplayGenerated.sendPlan, SingleRootReplayGenerated.returnPlan,
      Lynx.Shen.BasicRootRuleSpec.executeSelf, Lynx.Shen.BasicRootRuleSpec.executeReturn,
      Lynx.Shen.BasicRootRuleSpec.selfEnvironment, Lynx.Shen.BasicRootRuleSpec.returnEnvironment,
      Lynx.Shen.BasicRootRuleSpec.returnValue, Lynx.Shen.BasicRootRuleSpec.returnQueue,
      Lynx.Shen.BasicRootRuleSpec.returnMailbox, Lynx.Shen.SendRuleSpec.execute,
      Lynx.Shen.SendRuleSpec.evalEnvironment, Lynx.Shen.SendRuleSpec.evalQueue] <;>
    try (cases queue <;> simp [Lynx.Shen.HandleRuleSpec.execute, SingleRootReplayGenerated.handlePlan,
      Lynx.Shen.HandleRuleSpec.evalQueue, Lynx.Shen.HandleRuleSpec.evalMailbox, branchesEncoding, branchEncoding])

public theorem encodeMany_append (code : List Instruction → List SValue)
    (xs ys : List (Event × LocalState)) :
    encodeMany code (xs ++ ys) = (do
      let left ← encodeMany code xs
      let right ← encodeMany code ys
      pure (left ++ right)) := by
  simp [encodeMany, List.mapM_append]

/-- The exact source-gated dispatcher and the typed root program produce the
same ordered encoded transitions, including simultaneous own/handle choices. -/
public theorem composed_steps (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) :
    (encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))).map SValue.list =
      runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox) := by
  let state := LocalState.live env code queue mailbox
  let fuel := 4 * mailbox.length + 28
  obtain ⟨a, ha⟩ := rule_encoding_exists env code valid queue mailbox .self
  obtain ⟨b, hb⟩ := rule_encoding_exists env code valid queue mailbox .send
  obtain ⟨c, hc⟩ := rule_encoding_exists env code valid queue mailbox .receive
  obtain ⟨d, hd⟩ := rule_encoding_exists env code valid queue mailbox .returnValue
  obtain ⟨e, he⟩ := rule_encoding_exists env code valid queue mailbox .handle
  have ha' := branchesEncoding_to_many codeEncoding (applyRule .self state) a ha
  have hb' := branchesEncoding_to_many codeEncoding (applyRule .send state) b hb
  have hc' := branchesEncoding_to_many codeEncoding (applyRule .receive state) c hc
  have hd' := branchesEncoding_to_many codeEncoding (applyRule .returnValue state) d hd
  have he' := branchesEncoding_to_many codeEncoding (applyRule .handle state) e he
  have hself := (self_callback env code valid queue mailbox fuel).trans ha
  have hsend := (send_callback env code valid queue mailbox fuel).trans hb
  have hreceive := (receive_callback env code valid queue mailbox).trans hc
  have hreturn := (return_callback env code valid queue mailbox fuel).trans hd
  have hhandle := (handle_callback env code queue mailbox fuel).trans he
  rw [dispatch_correct _ _ a b c d e hself hsend hreceive hreturn hhandle]
  simp [Lynx.Shen.RootStepSpec.run, rootRules, encodeMany_append, ha', hb', hc', hd', he', state]

end Lynx.Shen.GeneratedShenSyntax
