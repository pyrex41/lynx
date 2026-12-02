module

public import Lynx.Shen.SingleRootVerdict
public import Lynx.Modules.Erlang.erlang

/-! A restricted representation of the translated Core shape for a closed
self-send followed by an infinite single-literal receive. This is not a JSON
decoder or a proof about the translator. -/

namespace Lynx.Shen.SingleRootCore

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSafety

/-- The portion of the translated Core grammar inspected by this experiment.
All other shapes are represented by `unsupported`. -/
public inductive Core where
  | var (name : Nat)
  | atom (value : String)
  | wildcard
  | remote (moduleName name : String) (arguments : List Core)
  | bind (binder computation body : Core)
  | ret (value : Core)
  | receive (timeout pattern guard body after : Core)
  | unsupported
  deriving Repr

/-- Recognize the exact Core structure, including the self binder, the send
callee and argument, a literal receive pattern, true guard, infinity timeout,
and the translated timeout arm. Variable IDs are checked before lowering. -/
@[expose] public def recognize : Core → Option (String × String × String)
  | .bind (.var id) (.remote "Erlang.erlang" "self" [])
      (.bind .wildcard (.remote "Erlang.erlang" "send" [.var target, .atom message])
        (.receive (.atom "infinity") (.atom pattern) (.ret (.atom "true"))
          (.ret (.atom result)) (.ret (.atom "true")))) =>
    if id = target then some (message, pattern, result) else none
  | _ => none

/-- Lower only the recognized shape. Internal names are fresh relative to the
restricted source grammar: source variables never occur in the continuation. -/
@[expose] public def lower (core : Core) : Option (List Instruction) := do
  let (message, pattern, result) ← recognize core
  pure [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
    .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))]

/-- The real translated Result shape before the root environment is supplied.
The receive binds no source variable, and its timeout arm is unreachable for
an infinite timeout. -/
@[expose] public def translated (message pattern result : String) : Lynx.Result Lynx.Term :=
  .get fun env => .send env.currentPid (.atom message)
    (.receive .infinity (fun _ term => match term with
      | .atom name => if name = pattern then some (() : Unit) else none
      | _ => none) (fun received => match received with
        | some () => .ok (.atom result)
        | none => .ok (.atom "true")))

/-- The selector emitted for a one-atom clause has no bound variables. -/
@[expose] public def coreSelect (pattern : String) (message : Lynx.Term) : Option Unit :=
  match message with
  | .atom name => if name = pattern then some (() : Unit) else none
  | _ => none

/-- On every representable message, the two selectors agree about whether the
message matches, despite carrying different clause binding types. -/
public theorem selector_agrees (pattern : String) (message : Value) :
    (coreSelect pattern (term message)).isSome =
      (selector (fun value => value == .atom pattern) (term message)).isSome := by
  simp only [selector, unterm_term, value_beq_atom]
  cases message with
  | atom name => by_cases h : name = pattern <;> simp [coreSelect, term, h]
  | integer value => simp [coreSelect, term]
  | pid id => simp [coreSelect, term]

/-- Both receive implementations pick the same oldest message and preserve
the same remaining mailbox on lists of representable values. -/
public theorem mailbox_selection (pattern : String) (mailbox : List Value) :
    (selectMessage (coreSelect pattern) (mailbox.map term)).map (fun (message, _, rest) => (message, rest)) =
      (selectMessage (selector (fun value => value == .atom pattern)) (mailbox.map term)).map
        (fun (message, _, rest) => (message, rest)) := by
  induction mailbox with
  | nil => rfl
  | cons head tail ih =>
    have agrees := selector_agrees pattern head
    cases left : coreSelect pattern (term head) with
    | none =>
      cases right : selector (fun value => value == .atom pattern) (term head) with
      | none =>
        simp only [List.map_cons, selectMessage, left, right]
        cases l : selectMessage (coreSelect pattern) (List.map term tail) with
        | none =>
          cases r : selectMessage (selector (fun value => value == .atom pattern)) (List.map term tail) with
          | none => rfl
          | some pair => simp [l, r] at ih
        | some leftPair =>
          rcases leftPair with ⟨lm, lv, lr⟩
          cases r : selectMessage (selector (fun value => value == .atom pattern)) (List.map term tail) with
          | none => simp [l, r] at ih
          | some rightPair =>
            rcases rightPair with ⟨rm, rv, rr⟩
            simp only [l, r, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ih
            simp [ih.1, ih.2]
      | some rightValue => simp [left, right] at agrees
    | some leftValue =>
      cases right : selector (fun value => value == .atom pattern) (term head) with
      | none => simp [left, right] at agrees
      | some rightValue => simp [selectMessage, left, right]

/-- On a matched clause, the source continuation and the lowered continuation
return the same Erlang value; neither uses the synthetic receive binder. -/
public theorem selected_continuation (result : String) (env : Env) (selected : Value) :
    compile [.returnValue (.literal (.atom result))] (("$receive", selected) :: env) =
      .ok (.atom result) := by rfl

/-- The recognized Core's translated computation. -/
@[expose] public def denote (core : Core) : Option (Lynx.Result Lynx.Term) :=
  match recognize core with
  | some (message, pattern, result) => some (translated message pattern result)
  | none => none

/-- Recognition and lowering cannot admit an ill-scoped reference continuation. -/
public theorem lower_safe {core instructions} (lowered : lower core = some instructions) :
    Safe [] instructions := by
  unfold lower at lowered
  cases recognized : recognize core with
  | none => simp [recognized] at lowered
  | some triple =>
    rcases triple with ⟨message, pattern, result⟩
    simp [recognized] at lowered
    subst instructions
    apply Safe.self
    apply Safe.send
    apply Safe.receive
    intro selected
    exact Safe.returnValue _ _ _ rfl

/-- After supplying the root PID, the actual translated first request has the
same target and payload as the lowered reference's first send. -/
public theorem root_prefix {core instructions} (lowered : lower core = some instructions)
    (env : Lynx.Environment) (root : env.currentPid = []) :
    ∃ message pattern result,
      denote core = some (translated message pattern result) ∧
      instructions = [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] ∧
      translated message pattern result = .get (fun e => .send e.currentPid (.atom message)
        (.receive .infinity (fun _ term => match term with
          | .atom name => if name = pattern then some (() : Unit) else none
          | _ => none) (fun received => match received with
            | some () => .ok (.atom result) | none => .ok (.atom "true")))) ∧
      (match translated message pattern result with | .get next => next env | _ => .error .exhausted) =
        .send [] (.atom message) (.receive .infinity (fun _ term => match term with
          | .atom name => if name = pattern then some (() : Unit) else none
          | _ => none) (fun received => match received with
            | some () => .ok (.atom result) | none => .ok (.atom "true"))) := by
  unfold lower at lowered
  cases found : recognize core with
  | none => simp [found] at lowered
  | some triple =>
    rcases triple with ⟨message, pattern, result⟩
    simp [found] at lowered
    exact ⟨message, pattern, result, by simp [denote, found], lowered.symm, rfl, by simp [translated, root]⟩

end Lynx.Shen.SingleRootCore
