module

public import Lynx.Shen.SingleRootCoreScheduler

/-! Exhaustive startup coverage for the closed translated self-send fragment.
This concerns the Lean reference machine and Lynx runtime, not executable Shen
or a verified Core/JSON decoder. -/

namespace Lynx.Shen.SingleRootStartup

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootSafety
open Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootCoreScheduler
open Lynx.Shen.SingleRootVerdict

@[expose] public def sent (message pattern result : String) : Lynx.Concurrent.Config Lynx.Term :=
  .running (state [] []) [([], Task.root (.send [] (.atom message) (sourceReceive pattern result)))] none false

@[expose] public def pending (message pattern result : String) : Lynx.Concurrent.Config Lynx.Term :=
  .running (state [.atom message] []) [([], Task.root (sourceReceive pattern result))] none false

@[expose] public def receiving (message pattern result : String) : Lynx.Concurrent.Config Lynx.Term :=
  .running (state [] [.atom message]) [([], Task.root (sourceReceive pattern result))] none false

public theorem first_successors (message pattern result : String) :
    (Lynx.Concurrent.Config.start {} (translated message pattern result) (fun _ _ => 0)).successors =
      [(.internal [], .start {} (.send [] (.atom message) (sourceReceive pattern result)) (fun _ _ => 0))] := by
  simp [Config.successors, translated, sourceReceive, coreSelect, funext_iff]
  intro x
  cases x <;> rfl

public theorem second_successors (message pattern result : String) :
    (Lynx.Concurrent.Config.start {} (.send [] (.atom message) (sourceReceive pattern result)) (fun _ _ => 0)).successors =
      [(.internal [], sent message pattern result)] := by
  simp [Config.successors, isRequest, initial_state, sent]

public theorem send_successors (message pattern result : String) :
    (sent message pattern result).successors =
      [(.send [] [] (.atom message), pending message pattern result)] := by
  rw [sent, root_successors, Task.transitions]
  change _ = [(Lynx.Concurrent.Event.send [] [] (term (.atom message)), pending message pattern result)]
  have own := self_send_task [] [] (Value.atom message) (sourceReceive pattern result)
  change (Task.root (.send [] (.atom message) (sourceReceive pattern result))).own (state [] []) [] = _ at own
  rw [own]
  simp [Task.handle, Task.choices, Task.root, State.process, State.record, state, record,
    Transition.apply, pending, term]
  have normalized := congrArg State.normalize (self_send_state [] [] (Value.atom message))
  rw [normalize_state] at normalized
  simpa [state, record, term] using normalized

public theorem delivery_successors (message pattern result : String) :
    (pending message pattern result).successors =
      [(.handle [] ⟨[], .message (.atom message)⟩, receiving message pattern result)] := by
  rw [pending, root_successors, Task.transitions]
  have waiting := source_receive_wait pattern result [.atom message] [] (by rfl)
  rw [waiting, handle_task [] [] (.atom message) (sourceReceive pattern result)]
  simp [Task.choices, Task.root, Transition.apply, normalize_state, receiving, term]

/-- A terminal run must take the unique enabled step. -/
public theorem run_unique {α : Type} {first next last : Lynx.Concurrent.Config α}
    {action : Lynx.Concurrent.Event} {events : List Lynx.Concurrent.Event} {outcome : Lynx.Outcome α}
    (only : first.successors = [(action, next)]) (run : Run first events last)
    (terminal : Terminal last outcome) :
    ∃ rest, events = action :: rest ∧ Run next rest last := by
  cases run with
  | refl =>
    have none := terminal.successors_eq_nil
    rw [only] at none
    contradiction
  | step firstStep rest =>
    rw [Step, only] at firstStep
    simp only [List.mem_singleton, Prod.mk.injEq] at firstStep
    obtain ⟨rfl, rfl⟩ := firstStep
    exact ⟨_, rfl, rest⟩

/-- Every terminal run must reach the same one-message receive state through
exactly these four steps; startup contributes one stuttering scheduler event. -/
public theorem startup_forced (message pattern result : String)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (translated message pattern result) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    ∃ tail, events = [.internal [], .internal [], .send [] [] (.atom message),
      .handle [] ⟨[], .message (.atom message)⟩] ++ tail ∧
      Run (receiving message pattern result) tail last := by
  obtain ⟨a, ea, ra⟩ := run_unique (first_successors message pattern result) run terminal
  obtain ⟨b, eb, rb⟩ := run_unique (second_successors message pattern result) ra terminal
  obtain ⟨c, ec, rc⟩ := run_unique (send_successors message pattern result) rb terminal
  obtain ⟨d, ed, rd⟩ := run_unique (delivery_successors message pattern result) rc terminal
  exact ⟨d, by simp [ea, eb, ec, ed], rd⟩

/-- Terminal source and reference states agree, including a blocked receive.
If the compiled root had a step, the phase simulation would give the source
an actual step, contradicting terminality. -/
public theorem phase_terminal {logical actual outcome}
    (phase : Phase logical actual) (safe : SafeState logical) (terminal : Terminal actual outcome) :
    Terminal (runtime logical) outcome := by
  cases phase with
  | compiled logical => exact terminal
  | receiving env pattern result queue mailbox =>
    have noRuntime : (runtime (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] queue mailbox)).successors = [] := by
      cases found : (runtime (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
          .returnValue (.literal (.atom result))] queue mailbox)).successors with
      | nil => rfl
      | cons first rest =>
        rcases first with ⟨actualEvent, target⟩
        have step : Step (runtime (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
          .returnValue (.literal (.atom result))] queue mailbox)) actualEvent target := by
          rw [Step, found]
          simp
        obtain ⟨referenceEvent, next, fragment, _, _, _⟩ :=
          step_reverse env _ queue mailbox safe actualEvent target step
        obtain ⟨sourceNext, sourceStep, _⟩ := phase_step_forward (Phase.receiving env pattern result queue mailbox) fragment
        have none := terminal.successors_eq_nil
        simp [Step, none] at sourceStep
    have sameOutcome : (runtime (.live env [.receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] queue mailbox)).outcome = outcome := by
      simpa [runtime, Config.outcome] using terminal.outcome_eq
    rw [← sameOutcome]
    exact .stuck noRuntime

/-- The startup prefix and receive-phase reverse simulation reflect every
actual terminal run to a reference fragment run, modulo one explicit stutter. -/
public theorem translated_terminal_reverse (message pattern result : String)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (translated message pattern result) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    ∃ actions final, events = .internal [] :: actions.map event ∧
      FragmentRun (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
        (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
        .returnValue (.literal (.atom result))] [] []) actions final ∧
      Terminal (runtime final) outcome := by
  obtain ⟨tail, traceEq, tailRun⟩ := startup_forced message pattern result run terminal
  let initial : LocalState := .live [("$send", .atom message), ("$self", .pid 0)]
    [.receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))]
    [] [.atom message]
  have safe : SafeState initial := by
    apply Safe.receive
    intro selected
    exact Safe.returnValue _ _ _ rfl
  have phase : Phase initial (receiving message pattern result) := .receiving ..
  obtain ⟨actions, final, eventsEq, reflected, finalPhase, finalSafe⟩ :=
    phase_run_reverse tailRun initial phase safe
  refine ⟨[.self 0, .send 0 0 (.atom message), .handle 0 0 (.atom message)] ++ actions, final, ?_, ?_,
    phase_terminal finalPhase finalSafe terminal⟩
  · simp [traceEq, eventsEq, event, term]
  · exact .step (.self ..) (.step (.send ..) (.step (.handle ..) reflected))

/-- A bounded reference verdict transfers to every terminal run of the actual
translated Result, with cutoffs, unsupported branches and deadlocks rejected. -/
public theorem translated_universal (message pattern result : String) (fuel : Nat)
    (property : ConcurrentMachine.Config → Bool)
    (checked : check fuel (reference (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] [])) property = true)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} (translated message pattern result) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    ∃ env queue mailbox value, outcome = .ok (term value) ∧
      property (reference (.stopped env queue mailbox value)) = true := by
  obtain ⟨actions, final, _, reflected, terminalRef⟩ :=
    translated_terminal_reverse message pattern result run terminal
  have safe : SafeState (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) := by
    apply Safe.self
    apply Safe.send
    apply Safe.receive
    intro selected
    exact Safe.returnValue _ _ _ rfl
  exact verdict_terminal_run reflected safe terminalRef fuel [] property (check_sound checked)

/-- For every recognized Core program, a verdict over the actual lowered code
transfers to its denoted translated Result. The grammar recognizer is a Lean
representation; this theorem does not validate an external JSON parser. -/
public theorem lowered_universal (core : Core) (code : List Instruction)
    (source : Lynx.Result Lynx.Term) (lowered : lower core = some code)
    (denoted : denote core = some source) (fuel : Nat) (property : ConcurrentMachine.Config → Bool)
    (checked : check fuel (reference (.live [] code [] [])) property = true)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} source (fun _ _ => 0)) events last) (terminal : Terminal last outcome) :
    ∃ env queue mailbox value, outcome = .ok (term value) ∧
      property (reference (.stopped env queue mailbox value)) = true := by
  obtain ⟨message, pattern, result, sourceEq, codeEq, _, _⟩ :=
    root_prefix lowered ({} : Lynx.Environment) rfl
  rw [denoted] at sourceEq
  have sourceEq : source = translated message pattern result := Option.some.inj sourceEq
  subst source
  subst code
  exact translated_universal message pattern result fuel property checked run terminal

end Lynx.Shen.SingleRootStartup
