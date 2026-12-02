module

public import Lynx.Shen.SingleRootCore

/-! Scheduler correspondence for the literal receive emitted by translated
Core. The source carries `Unit` while the reference carries a `Value`; both
continuations ignore that payload and return the same literal. -/

namespace Lynx.Shen.SingleRootCoreScheduler

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootCore

@[expose] public def sourceReceive (pattern result : String) : Lynx.Result Lynx.Term :=
  .receive .infinity (fun _ => coreSelect pattern) fun reply =>
    match reply with
    | some () => .ok (.atom result)
    | none => .ok (.atom "true")

/-- A reference selection determines the same source message and remainder,
with the source clause carrying `Unit` rather than the reference value. -/
public theorem source_select (pattern : String) (mailbox : List Value)
    (selected : Value) (remaining : List Value)
    (found : select (fun value => value == .atom pattern) mailbox = some (selected, remaining)) :
    selectMessage (coreSelect pattern) (mailbox.map term) =
      some (term selected, (), remaining.map term) := by
  have agrees := mailbox_selection pattern mailbox
  rw [selectMessage_term, found] at agrees
  cases source : selectMessage (coreSelect pattern) (mailbox.map term) with
  | none => simp [source] at agrees
  | some triple =>
    rcases triple with ⟨message, payload, rest⟩
    cases payload
    simp only [source, Option.map_some, Option.some.injEq, Prod.mk.injEq] at agrees
    simp [agrees.1, agrees.2]

/-- When the reference has no matching message, the source receive also
waits; the infinite timeout cannot produce a timeout continuation. -/
public theorem source_select_none (pattern : String) (mailbox : List Value)
    (missing : select (fun value => value == .atom pattern) mailbox = none) :
    selectMessage (coreSelect pattern) (mailbox.map term) = none := by
  have agrees := mailbox_selection pattern mailbox
  rw [selectMessage_term, missing] at agrees
  cases source : selectMessage (coreSelect pattern) (mailbox.map term) with
  | none => rfl
  | some triple => rcases triple with ⟨message, payload, rest⟩; simp [source] at agrees

public theorem source_receive_wait (pattern result : String) (queue mailbox : List Value)
    (missing : select (fun value => value == .atom pattern) mailbox = none) :
    (Task.root (sourceReceive pattern result)).own (state queue mailbox) [] = [] := by
  simp [sourceReceive, Task.own, Task.root, State.process, State.record, state, record,
    source_select_none pattern mailbox missing]

/-- The source root's successful receive has precisely the selected message,
mailbox and literal continuation represented by the reference step. -/
public theorem source_receive_task (pattern result : String) (queue mailbox : List Value)
    (selected : Value) (remaining : List Value)
    (found : select (fun value => value == .atom pattern) mailbox = some (selected, remaining)) :
    (Task.root (sourceReceive pattern result)).own (state queue mailbox) [] =
      [{event := .receive [] (term selected), state := state queue remaining,
        tasks := [([], Task.root (.ok (.atom result)))]}] := by
  simp [sourceReceive, Task.own, Task.root, State.process, State.record, state, record,
    source_select pattern mailbox selected remaining found, State.modify, State.set,
    insertRecord, Kernel.insertSorted_eq, insertSorted]

/-- The matching receive is an actual global scheduler step, paired with the
reference-oracle step and its corresponding compiled continuation. -/
public theorem receive_correspondence (env : Env) (pattern result : String)
    (queue mailbox : List Value) (selected : Value) (remaining : List Value)
    (found : select (fun value => value == .atom pattern) mailbox = some (selected, remaining)) :
    let code := [.receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))]
    let next := LocalState.live (("$receive", selected) :: env)
      [.returnValue (.literal (.atom result))] queue remaining
    Branch.step (.receive 0 selected) (reference next) ∈ choices (reference (.live env code queue mailbox)) ∧
      Step (.running (state queue mailbox) [([], Task.root (sourceReceive pattern result))] none false)
        (.receive [] (term selected)) (runtime next) := by
  refine ⟨(step_forward (.receive env "$receive" [.returnValue (.literal (.atom result))]
      queue mailbox (.atom pattern) selected remaining found)).1, ?_⟩
  let transition : Transition Lynx.Term :=
    {event := .receive [] (term selected), state := state queue remaining,
      tasks := [([], Task.root (.ok (.atom result)))]}
  have enabled : transition ∈ (Task.root (sourceReceive pattern result)).transitions
      (state queue mailbox) [] := by
    simp [Task.transitions, source_receive_task pattern result queue mailbox selected remaining found, transition]
  have step := root_task_step (state queue mailbox) (Task.root (sourceReceive pattern result)) transition enabled
  simpa [transition, Transition.apply, normalize_state, runtime, compile, value, term] using step

/-- The translated source reaches the related receive phase from a fresh root.
The second internal event is scheduler startup and consumes no reference
instruction. -/
public theorem translated_receive_prefix (message pattern result : String) :
    Run (.start {} (translated message pattern result) (fun _ _ => 0))
      [.internal [], .internal [], .send [] [] (.atom message),
        .handle [] ⟨[], .message (.atom message)⟩]
      (.running (state [] [.atom message]) [([], Task.root (sourceReceive pattern result))] none false) := by
  have initial : Step (.start {} (translated message pattern result) (fun _ _ => 0))
      (.internal []) (.start {} (.send [] (.atom message) (sourceReceive pattern result)) (fun _ _ => 0)) := by
    simp [Step, Config.successors, translated, sourceReceive, coreSelect, funext_iff]
    intro x
    cases x <;> rfl
  apply Run.step initial
  apply Run.step (start_self_send (.atom message) (sourceReceive pattern result))
  apply Run.step (by simpa [term, normalize_state] using
    (self_send_step [] [] (Value.atom message) (sourceReceive pattern result)))
  apply Run.step (by simpa [term] using handle_step [] [] (Value.atom message) (sourceReceive pattern result))
  exact .refl

/-- The corresponding reference prefix consumes self, send, and signal
handling; the actual startup has one additional internal scheduler event. -/
public theorem reference_receive_prefix (message pattern result : String) :
    FragmentRun (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] [])
      [.self 0, .send 0 0 (.atom message), .handle 0 0 (.atom message)]
      (.live [("$send", .atom message), ("$self", .pid 0)]
        [.receive "$receive" (.equals (.literal (.atom pattern))),
          .returnValue (.literal (.atom result))] [] [.atom message]) := by
  apply FragmentRun.step (.self ..)
  apply FragmentRun.step (.send ..)
  apply FragmentRun.step (.handle ..)
  exact .refl _

/-- During the receive phase, the source Result has a Unit-valued selector;
after a successful receive it joins the ordinary compiled-state relation. -/
public inductive Phase : LocalState → Lynx.Concurrent.Config Lynx.Term → Prop where
  | receiving (env : Env) (pattern result : String) (queue mailbox : List Value) :
      Phase (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] queue mailbox)
        (.running (state queue mailbox) [([], Task.root (sourceReceive pattern result))] none false)
  | compiled (logical : LocalState) : Phase logical (runtime logical)

/-- Every actual scheduler step during source receive is reflected by one
reference fragment step. Both a successful receive and delivery of the oldest
queued signal are covered; a missing match has no receive transition. -/
public theorem receive_step_reverse (env : Env) (pattern result : String)
    (queue mailbox : List Value) (actual : Lynx.Concurrent.Event)
    (target : Lynx.Concurrent.Config Lynx.Term)
    (step : Step (.running (state queue mailbox) [([], Task.root (sourceReceive pattern result))] none false)
      actual target) :
    ∃ action next,
      FragmentStep (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] queue mailbox) action next ∧
      event action = actual ∧ Phase next target := by
  obtain ⟨transition, ownOrHandle, eventEq, stateEq⟩ :=
    SingleRootSafety.root_step_cases queue mailbox (sourceReceive pattern result) actual target step
  rcases ownOrHandle with own | handled
  · cases found : select (fun value => value == .atom pattern) mailbox with
    | none =>
      rw [source_receive_wait pattern result queue mailbox found] at own
      simp at own
    | some pair =>
      rcases pair with ⟨selected, remaining⟩
      rw [source_receive_task pattern result queue mailbox selected remaining found] at own
      simp only [List.mem_singleton] at own
      subst transition
      refine ⟨.receive 0 selected, .live (("$receive", selected) :: env)
        [.returnValue (.literal (.atom result))] queue remaining,
        .receive _ _ _ _ _ _ _ _ found, ?_, ?_⟩
      · simpa [event] using eventEq
      · have equal : runtime (.live (("$receive", selected) :: env)
          [.returnValue (.literal (.atom result))] queue remaining) = target := by
          simpa [runtime, compile, value, term, Transition.apply, normalize_state] using stateEq
        rw [← equal]
        exact .compiled _
  · cases queue with
    | nil => simp [Task.handle, State.process, State.record, state, record] at handled
    | cons message queue =>
      rw [handle_task queue mailbox message (sourceReceive pattern result)] at handled
      simp only [List.mem_singleton] at handled
      subst transition
      refine ⟨.handle 0 0 message, .live env [.receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] queue (mailbox ++ [message]), .handle .., ?_, ?_⟩
      · simpa [event] using eventEq
      · have equal : (.running (state queue (mailbox ++ [message]))
          [([], Task.root (sourceReceive pattern result))] none false : Lynx.Concurrent.Config Lynx.Term) = target := by
          simpa [Transition.apply, normalize_state] using stateEq
        rw [← equal]
        exact .receiving ..

/-- Every reference step from a related receive phase is also an actual step;
the source reaches a compiled continuation on selection. -/
public theorem phase_step_forward {logical next actual referenceAction}
    (phase : Phase logical actual) (fragment : FragmentStep logical referenceAction next) :
    ∃ target, Step actual (event referenceAction) target ∧ Phase next target := by
  cases phase with
  | compiled logical =>
    exact ⟨runtime next, (step_forward fragment).2, .compiled _⟩
  | receiving env pattern result queue mailbox =>
    cases fragment with
    | receive _ _ _ _ _ _ selected remaining found =>
      exact ⟨runtime _, (receive_correspondence env pattern result queue mailbox selected remaining found).2,
        .compiled _⟩
    | handle _ _ queue mailbox message =>
      exact ⟨_, by simpa [event] using handle_step queue mailbox message (sourceReceive pattern result),
        .receiving ..⟩

/-- Every finite reference fragment run lifts to a source runtime run while
maintaining the phase relation. -/
public theorem phase_run_forward {logical final actions} (run : FragmentRun logical actions final) :
    ∀ actual, Phase logical actual →
      ∃ target, Run actual (actions.map event) target ∧ Phase final target := by
  induction run with
  | refl logical =>
    intro actual phase
    exact ⟨actual, .refl, phase⟩
  | step fragment _ ih =>
    intro actual phase
    obtain ⟨middle, actualStep, middlePhase⟩ := phase_step_forward phase fragment
    obtain ⟨target, tail, finalPhase⟩ := ih middle middlePhase
    exact ⟨target, .step actualStep tail, finalPhase⟩

/-- Every transition from a safe related state is reflected and preserves the
phase relation, including after the source and reference continuations join. -/
public theorem phase_step_reverse {logical actual target action}
    (phase : Phase logical actual) (safe : SingleRootSafety.SafeState logical)
    (step : Step actual action target) :
    ∃ referenceAction next, FragmentStep logical referenceAction next ∧
      event referenceAction = action ∧ Phase next target ∧ SingleRootSafety.SafeState next := by
  cases phase with
  | receiving env pattern result queue mailbox =>
    obtain ⟨referenceAction, next, fragment, eventEq, related⟩ :=
      receive_step_reverse env pattern result queue mailbox action target step
    exact ⟨referenceAction, next, fragment, eventEq, related, SingleRootSafety.FragmentStep.safe fragment safe⟩
  | compiled logical =>
    cases logical with
    | live env code queue mailbox =>
      obtain ⟨referenceAction, next, fragment, eventEq, equal, nextSafe⟩ :=
        SingleRootSafety.step_reverse env code queue mailbox safe action target step
      rw [← equal]
      exact ⟨referenceAction, next, fragment, eventEq, .compiled _, nextSafe⟩
    | stopped env queue mailbox result =>
      have none := (returned_terminal queue mailbox result).successors_eq_nil
      simp [runtime, Step, none] at step

/-- Every finite actual run from a safe source receive state is matched by a
reference fragment run with the same mapped events and related final state. -/
public theorem phase_run_reverse {actual last events} (run : Run actual events last) :
    ∀ logical, Phase logical actual → SingleRootSafety.SafeState logical →
      ∃ actions final, events = actions.map event ∧ FragmentRun logical actions final ∧
        Phase final last ∧ SingleRootSafety.SafeState final := by
  induction run with
  | refl =>
    intro logical phase safe
    exact ⟨[], logical, rfl, .refl _, phase, safe⟩
  | step actualStep _ ih =>
    intro logical phase safe
    obtain ⟨referenceAction, middle, fragment, eventEq, nextPhase, nextSafe⟩ :=
      phase_step_reverse phase safe actualStep
    obtain ⟨actions, final, traceEq, tail, finalPhase, finalSafe⟩ := ih middle nextPhase nextSafe
    refine ⟨referenceAction :: actions, final, ?_, .step fragment tail, finalPhase, finalSafe⟩
    simp only [List.map_cons]
    rw [← eventEq, traceEq]

end Lynx.Shen.SingleRootCoreScheduler
