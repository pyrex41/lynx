module

public import LynxTest.ShenSelfKillSyntax
public import LynxTest.ShenSelfKillDispatch
meta import LynxTest.ProofAudit

/-! A typed, higher-order syntax for reconstructing the frozen self-kill
slice. The constructors make its calls, closure, guard and receive branches
explicit; denotation composes their runtime meanings. This is an isolated
model, not a decoder for JSON or an implementation of Shen.

Higher-order bind continuations and the modeled receive clause are Lean
functions. Consequently the equality to the rendered program below is a
kernel-checked reconstruction, not yet a proof that arbitrary accepted JSON
decodes into this syntax. -/
@[expose] public section
namespace LynxTest.ShenSelfKillReconstruct

open Lynx

/-- The two clause forms needed by the generated receive. -/
inductive Clause where
  | survived (atom : String)
  | exited (tag reason : String) (child : Term)

/-- The choice between the two generated arms, in source order. -/
structure Clauses where
  first : Clause
  second : Clause

def selectSecond (clause : Clause) (env : Environment) (message : Term) :
    Option (Sum Unit Unit) :=
  match clause, message with
  | .exited "EXIT" "alma" child, .tuple ⟨[.atom "EXIT", sender, .atom "alma"]⟩ =>
      match Result.toExceptRead (Result.ofExcept (Erlang.erlang.«=:=/2» sender child))
          env (by simp (config := { maxDischargeDepth := 64 })) with
      | .ok (.atom "true") => some (.inr ())
      | _ => none
  | _, _ => none

def select (clauses : Clauses) (env : Environment) (message : Term) :
    Option (Sum Unit Unit) :=
  match clauses.first, message with
  | .survived "survived", .atom "survived" => some (.inl ())
  | _, _ => selectSecond clauses.second env message

/-- Syntax nodes for the operations used by the two closure bodies, parent,
and final expectation. The closure value carries its actual name and capture. -/
inductive Code : Type → Type 1 where
  | pure {α : Type} (value : α) : Code α
  | bind {α β : Type} (first : Code α) (next : α → Code β) : Code β
  | self : Code Term
  | flag (name value : Term) : Code Term
  | closure (moduleName functionName : String) (capture : Term) : Code Term
  | spawnLink (function : Term) : Code Term
  | exit (target reason : Term) : Code Term
  | exitSignal (target reason : Term) : Code Term
  | send (target message : Term) : Code Term
  | receive (timeout : Term) (clauses : Clauses) : Code Term
  | equal (left right : Term) : Code Term

def denote (dispatch : Dispatcher) : Code α → Result α
  | .pure value => pure value
  | .bind first next => denote dispatch first >>= fun value => denote dispatch (next value)
  | .self => Erlang.erlang.«self/0» dispatch
  | .flag name value => Erlang.erlang.«process_flag/2» dispatch name value
  | .closure moduleName functionName capture =>
      pure (.function false moduleName functionName 0 #[capture])
  | .spawnLink function => Erlang.erlang.«spawn_link/1» dispatch function
  | .exit target reason => Erlang.erlang.«exit/2» dispatch target reason
  | .exitSignal target reason => Erlang.erlang.«exit_signal/2» dispatch target reason
  | .send target message => Erlang.erlang.«send/2» dispatch target message
  | .receive timeout clauses =>
      match dispatch with
      | .mk _ _ _ (some _) =>
          Result.receiveWith timeout (select clauses) (fun
            | some received =>
              match received with
              | .inl () => .error (.error (.atom "oops"))
              | .inr () => pure (.atom "ok")
            | none => pure (.atom "true"))
      | _ => .error .exhausted
  | .equal left right => Result.ofExcept (Erlang.erlang.«==/2» left right)

def child (asynchronous : Bool) (parent : Term) : Code Term :=
  .bind .self fun self =>
    .bind (if asynchronous then .exitSignal self (.atom "alma") else .exit self (.atom "alma")) fun _ =>
      .send parent (.atom "survived")

def parent : Code Term :=
  .bind .self fun self =>
    .bind (.flag (.atom "trap_exit") (.atom "true")) fun _ =>
      .bind (.closure "Elixir.SelfKillProofsTest" "-self_kill/0-fun-0-" self) fun function =>
        .bind (.spawnLink function) fun child =>
          .receive (.atom "infinity")
            ⟨.survived "survived", .exited "EXIT" "alma" child⟩

def expectation : Code Term :=
  .bind parent fun result => .equal result (.atom "ok")

theorem select_rendered (child : Term) (env : Environment) (message : Term) :
    select ⟨.survived "survived", .exited "EXIT" "alma" child⟩ env message =
      (match message with
       | .atom "survived" => some (.inl ())
       | _ =>
         match message with
         | .tuple ⟨[.atom "EXIT", sender, .atom "alma"]⟩ =>
           match Result.toExceptRead (Result.ofExcept (Erlang.erlang.«=:=/2» sender child))
               env (by simp (config := { maxDischargeDepth := 64 })) with
           | .ok (.atom "true") => some (.inr ())
           | _ => none
         | _ => none) := by
  cases message <;> simp [select, selectSecond]
  all_goals split <;> simp_all

theorem child_kill_rendered (dispatch : Dispatcher) (capture : Term) :
    denote dispatch (child false capture) =
      ShenGeneratedSelfKill.«-self_kill/0-fun-0-/1» dispatch capture := by
  rfl

theorem child_signal_rendered (dispatch : Dispatcher) (capture : Term) :
    denote dispatch (child true capture) =
      ShenGeneratedSelfKill.«-self_signal/0-fun-0-/1» dispatch capture := by
  rfl

theorem parent_rendered (dispatch : Dispatcher) :
    denote dispatch parent = ShenGeneratedSelfKill.«self_kill/0» dispatch := by
  have selector (child : Term) :
      select ⟨.survived "survived", .exited "EXIT" "alma" child⟩ =
        fun env message =>
          match message with
          | .atom "survived" => some (.inl ())
          | _ =>
            match message with
            | .tuple ⟨[.atom "EXIT", sender, .atom "alma"]⟩ =>
              match Result.toExceptRead (Result.ofExcept (Erlang.erlang.«=:=/2» sender child))
                  env (by simp (config := { maxDischargeDepth := 64 })) with
              | .ok (.atom "true") => some (.inr ())
              | _ => none
            | _ => none := by
    funext env message
    exact select_rendered child env message
  cases dispatch with
  | mk lookup call exhausted next =>
    cases next <;>
      simp [parent, denote, ShenGeneratedSelfKill.«self_kill/0», selector]
    congr 1

theorem expectation_rendered (dispatch : Dispatcher) :
    denote dispatch expectation =
      ShenGeneratedSelfKill.«self_kill_is_final:ensures/0» dispatch := by
  simp [expectation, denote, ShenGeneratedSelfKill.«self_kill_is_final:ensures/0»,
    parent_rendered]

/-- The closed table syntax records both names and the distinct synchronous
and asynchronous child bodies. `args` and capture arities are checked by the
compiled closure, just as in the rendered table. -/
structure Entry where
  moduleName : String
  name : String
  arity : Nat
  captures : Nat
  asynchronous : Bool

def entries : List Entry :=
  [⟨"Elixir.SelfKillProofsTest", "-self_kill/0-fun-0-", 0, 1, false⟩,
   ⟨"Elixir.SelfKillProofsTest", "-self_signal/0-fun-0-", 0, 1, true⟩]

def compileEntry (entry : Entry) : Term.FunDef :=
  ⟨entry.moduleName, entry.name, entry.arity,
    .effectful fun dispatch captures args =>
      match captures.toList, args.toList with
      | [capture], [] =>
          if entry.captures == 1 then denote dispatch (child entry.asynchronous capture)
          else .error (.error (.atom "badarg"))
      | _, _ => .error (.error (.atom "badarg"))⟩

def reconstructedTable : Term.FunTable := entries.map compileEntry

/-- Strict field-level recognition of the two transported calls. The entire
modeled node, including arguments and purity, must match; this is not a
general-purpose Core decoder. -/
inductive CallKind where
  | selfExit
  | childEquality

def classifyCall (fields : List (String × Lynx.Shen.GeneratedShenSyntax.SValue)) :
    Option CallKind :=
  match fields with
  | [("args", .list [.symbol "ja", .list [
       .list [.symbol "jo", .list [
         .list [.string "kind", .string "var"],
         .list [.string "name", .list [.symbol "ji", .string "1"]]]],
       .list [.symbol "jo", .list [
         .list [.string "kind", .string "atom"],
         .list [.string "value", .string "alma"]]]]]),
     ("kind", .string "remote_call"), ("module", .string "Erlang.erlang"),
     ("name", .string "exit"), ("purity", .string "concurrent")] => some .selfExit
  | [("args", .list [.symbol "ja", .list [
       .list [.symbol "jo", .list [
         .list [.string "kind", .string "var"],
         .list [.string "name", .list [.symbol "ji", .string "4"]]]],
       .list [.symbol "jo", .list [
         .list [.string "kind", .string "var"],
         .list [.string "name", .string "_child@1"]]]]]),
     ("kind", .string "remote_call"), ("module", .string "Erlang.erlang"),
     ("name", .string "=:="), ("purity", .string "pure")] => some .childEquality
  | _ => none

theorem classify_exit :
    classifyCall ShenSelfKillSyntax.exitFields = some .selfExit := by rfl

theorem classify_guard :
    classifyCall ShenSelfKillSyntax.guardFields = some .childEquality := by rfl

theorem rejects_async_mutation :
    classifyCall (ShenSelfKillSyntax.exitFields.map fun (key, value) =>
      (key, if key = "name" then .string "exit_signal" else value)) = none := by rfl

theorem rejects_guard_mutation :
    classifyCall (ShenSelfKillSyntax.guardFields.map fun (key, value) =>
      (key, if key = "name" then .string "==" else value)) = none := by rfl

/-- Reconstruction is conditional on both strictly recognized call nodes.
The surrounding program and table remain this deliberately fixed slice. -/
def reconstruct (exitNode guardNode : List (String × Lynx.Shen.GeneratedShenSyntax.SValue)) :
    Option (Code Term × Term.FunTable) :=
  match classifyCall exitNode, classifyCall guardNode with
  | some .selfExit, some .childEquality => some (expectation, reconstructedTable)
  | _, _ => none

theorem selected_nodes_reconstruct :
    reconstruct ShenSelfKillSyntax.exitFields ShenSelfKillSyntax.guardFields =
      some (expectation, reconstructedTable) := by rfl

theorem table_rendered : reconstructedTable = ShenGeneratedSelfKill.fun_table := by
  simp [reconstructedTable, entries, compileEntry, ShenGeneratedSelfKill.fun_table,
    child_kill_rendered, child_signal_rendered]
  constructor <;> funext dispatch captures args <;> split <;> simp_all

/-- The compositional syntax and reconstructed two-entry table satisfy the
same all-runs law, with no appeal to the witness walk. -/
theorem reconstructed_all_runs :
    Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch expectation)
      reconstructedTable 2) (.ok (.atom "true")) := by
  rw [table_rendered]
  simpa [Lynx.apply, expectation_rendered] using ShenGeneratedSelfKill.self_kill_is_final

/-- Any successful reconstruction has the proven all-runs denotation. -/
theorem reconstructed_sound (exitNode guardNode : List (String × Lynx.Shen.GeneratedShenSyntax.SValue))
    (code : Code Term) (table : Term.FunTable)
    (accepted : reconstruct exitNode guardNode = some (code, table)) :
    Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch code) table 2)
      (.ok (.atom "true")) := by
  simp only [reconstruct] at accepted
  split at accepted
  · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
    rcases accepted with ⟨rfl, rfl⟩
    exact reconstructed_all_runs
  · contradiction

/-- The modeled transport nodes are the fields the strict classifier
reconstructs, and that reconstructed syntax has the all-runs property. -/
theorem transported_nodes_all_runs :
    Lynx.Shen.ReplayTransport.toSValue
        (Lynx.Shen.ReplayTransport.expected ShenSelfKillSyntax.exitCall) =
      some (Lynx.Shen.GeneratedShenSyntax.fieldObjectEncoding ShenSelfKillSyntax.exitFields) ∧
    Lynx.Shen.ReplayTransport.toSValue
        (Lynx.Shen.ReplayTransport.expected ShenSelfKillSyntax.guardCall) =
      some (Lynx.Shen.GeneratedShenSyntax.fieldObjectEncoding ShenSelfKillSyntax.guardFields) ∧
    reconstruct ShenSelfKillSyntax.exitFields ShenSelfKillSyntax.guardFields =
      some (expectation, reconstructedTable) ∧
    Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch expectation)
      reconstructedTable 2) (.ok (.atom "true")) :=
  ⟨ShenSelfKillSyntax.exit_transport, ShenSelfKillSyntax.guard_transport,
    selected_nodes_reconstruct, reconstructed_all_runs⟩

end LynxTest.ShenSelfKillReconstruct

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReconstruct
