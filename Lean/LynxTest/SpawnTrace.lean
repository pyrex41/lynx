import LynxTest.ProofAudit
import Lynx.Shen.ConcurrentRefinement
import Lynx

/-! Indexed, two-machine replay for one closed spawn/send/receive shape.
This is a Lean model audit, not a proof of the Shen source or of arbitrary
spawned programs. Each machine's branch indices are recorded separately. -/
namespace LynxTest.SpawnTrace

open Lynx Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.ConcurrentReference

def model (message : Value) : Lynx.Shen.ConcurrentMachine.Config :=
  ⟨1, [⟨0, [], [.spawn "child" [.send "sent" (.literal (.pid 0)) (.literal message),
    .returnValue (.literal message)], .receive "received" .any,
    .returnValue (.variable "received")], [], [], .running⟩]⟩

def program (message : Value) : Lynx.Result :=
  .schedule {} (.send [] (term message) (.ok (term message))) fun _ =>
    .receive .infinity (fun _ value => some value) fun value =>
      match value with
      | some value => .ok value
      | none => .error .exhausted

/-- The format admits only the six events of this closed fragment. -/
inductive Action where
  | spawn | send | handle | receive | parentExit | childExit
  deriving Repr, DecidableEq, BEq

structure Choice where
  action : Action
  referenceIndex : Nat
  runtimeIndex : Nat
  deriving Repr, DecidableEq, BEq

def referenceEvent (message : Value) : Action → Lynx.Shen.ConcurrentMachine.Event
  | .spawn => .spawn 0 1
  | .send => .send 1 0 message
  | .handle => .handle 0 1 message
  | .receive => .receive 0 message
  | .parentExit => .exit 0 message
  | .childExit => .exit 1 message

def runtimeEvent (message : Value) : Action → Lynx.Concurrent.Event
  | .spawn => .spawn [] [1]
  | .send => .send [1] [] (term message)
  | .handle => .handle [] ⟨[1], .message (term message)⟩
  | .receive => .receive [] (term message)
  | .parentExit => .exit [] (.atom "normal")
  | .childExit => .exit [1] (.atom "normal")

def referenceReplay : List Choice → Lynx.Shen.ConcurrentMachine.Config →
    Option (List Lynx.Shen.ConcurrentMachine.Event × Lynx.Shen.ConcurrentMachine.Config)
  | [], config => some ([], config)
  | choice :: rest, config => do
    let .step event next ← (choices config)[choice.referenceIndex]? | none
    let (events, last) ← referenceReplay rest next
    some (event :: events, last)

def runtimeReplay : List Choice → Lynx.Concurrent.Config Lynx.Term →
    Option (List Lynx.Concurrent.Event × Lynx.Concurrent.Config Lynx.Term)
  | [], config => some ([], config)
  | choice :: rest, config => do
    let (event, next) ← config.successors[choice.runtimeIndex]?
    let (events, last) ← runtimeReplay rest next
    some (event :: events, last)

def runtimeStart (message : Value) (trace : List Choice) :
    Option (List Lynx.Concurrent.Event × Lynx.Concurrent.Config Lynx.Term) :=
  do
    let (event, next) ← (Lynx.Concurrent.Config.start {} (program message) (fun _ _ => 0)).successors[0]?
    let (events, last) ← runtimeReplay trace next
    some (event :: events, last)

/-- Exact event matching is stated as a proposition, not approximated by
printing events or by a lossy comparison of payloads. -/
def Check (message : Value) (trace : List Choice)
    (final : Lynx.Shen.ConcurrentMachine.Config) (last : Lynx.Concurrent.Config Lynx.Term) : Prop :=
  referenceReplay trace (model message) =
      some (trace.map (referenceEvent message ∘ Choice.action), final) ∧
  runtimeStart message trace =
      some (.internal [] :: trace.map (runtimeEvent message ∘ Choice.action), last)

def witness : List Choice :=
  [.mk .spawn 0 0, .mk .send 0 0, .mk .handle 0 0,
   .mk .receive 0 0, .mk .parentExit 0 0, .mk .childExit 0 0]

def childFirst : List Choice :=
  [.mk .spawn 0 0, .mk .send 0 0, .mk .childExit 1 1,
   .mk .handle 0 0, .mk .receive 0 0, .mk .parentExit 0 0]

theorem referenceReplay_sound (trace : List Choice)
    (start last : Lynx.Shen.ConcurrentMachine.Config)
    (events : List Lynx.Shen.ConcurrentMachine.Event)
    (h : referenceReplay trace start = some (events, last)) :
    ReferenceRun start events last := by
  induction trace generalizing start events with
  | nil =>
    simp [referenceReplay] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl
  | cons choice rest ih =>
    cases selected : (choices start)[choice.referenceIndex]? with
    | none => simp [referenceReplay, selected] at h
    | some branch =>
      cases branch with
      | unsupported reason => simp [referenceReplay, selected] at h
      | step event next =>
        cases replayed : referenceReplay rest next with
        | none => simp [referenceReplay, selected, replayed] at h
        | some pair =>
          rcases pair with ⟨tail, final⟩
          simp [referenceReplay, selected, replayed] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .step (List.mem_of_getElem? selected) (ih next tail replayed)

theorem check_reference_sound (message : Value) (trace : List Choice)
    (final : Lynx.Shen.ConcurrentMachine.Config) (last : Lynx.Concurrent.Config Lynx.Term)
    (h : Check message trace final last) :
    ReferenceRun (model message) (trace.map (referenceEvent message ∘ Choice.action)) final :=
  referenceReplay_sound trace _ _ _ h.1

theorem runtimeReplay_sound (trace : List Choice) (start last : Lynx.Concurrent.Config Lynx.Term)
    (events : List Lynx.Concurrent.Event)
    (h : runtimeReplay trace start = some (events, last)) :
    Lynx.Concurrent.Run start events last := by
  induction trace generalizing start events with
  | nil =>
    simp [runtimeReplay] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl
  | cons choice rest ih =>
    cases selected : start.successors[choice.runtimeIndex]? with
    | none => simp [runtimeReplay, selected] at h
    | some pair =>
      rcases pair with ⟨event, next⟩
      cases replayed : runtimeReplay rest next with
      | none => simp [runtimeReplay, selected, replayed] at h
      | some pair =>
        rcases pair with ⟨tail, final⟩
        simp [runtimeReplay, selected, replayed] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .step (List.mem_of_getElem? selected) (ih next tail replayed)

theorem check_runtime_sound (message : Value) (trace : List Choice)
    (final : Lynx.Shen.ConcurrentMachine.Config) (last : Lynx.Concurrent.Config Lynx.Term)
    (h : Check message trace final last) :
    Lynx.Concurrent.Run (.start {} (program message) (fun _ _ => 0))
      (.internal [] :: trace.map (runtimeEvent message ∘ Choice.action)) last := by
  rcases h with ⟨_, h⟩
  unfold runtimeStart at h
  cases selected : (Lynx.Concurrent.Config.start {} (program message) (fun _ _ => 0)).successors[0]? with
  | none => simp [selected] at h
  | some pair =>
    rcases pair with ⟨event, next⟩
    cases replayed : runtimeReplay trace next with
    | none => simp [selected, replayed] at h
    | some pair =>
      rcases pair with ⟨events, final⟩
      simp [selected, replayed] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .step (List.mem_of_getElem? selected) (runtimeReplay_sound trace next _ _ replayed)

set_option maxRecDepth 4096 in
theorem witness_checks (message : Value) :
    ∃ final last, Check message witness final last := by
  refine ⟨((referenceReplay witness (model message)).getD ([], model message)).2,
    ((runtimeStart message witness).getD ([], .start {} (program message) (fun _ _ => 0))).2, ?_⟩
  constructor <;> rfl

set_option maxRecDepth 4096 in
theorem childFirst_checks (message : Value) :
    ∃ final last, Check message childFirst final last := by
  refine ⟨((referenceReplay childFirst (model message)).getD ([], model message)).2,
    ((runtimeStart message childFirst).getD ([], .start {} (program message) (fun _ _ => 0))).2, ?_⟩
  constructor <;> rfl

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.SpawnTrace

end LynxTest.SpawnTrace
