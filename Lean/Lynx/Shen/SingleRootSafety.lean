module

public import Lynx.Shen.SingleRootSimulation
public import Lynx.Concurrent.Termination

/-! Reverse-step and termination facts for the same restricted single-root
reference fragment. No certificate acceptance is wired to these results. -/

namespace Lynx.Shen.SingleRootSafety

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation

/-- The final return variable is bound on every possible receive continuation.
Sends and exact-value receive selectors remain literal, as in `Supported`. -/
public inductive Safe : Env → List Instruction → Prop where
  | returnValue (env expression result) : value env expression = some result →
      Safe env [.returnValue expression]
  | self (env name rest) : Safe ((name, .pid 0) :: env) rest → Safe env (.self name :: rest)
  | send (env name message rest) : Safe ((name, message) :: env) rest →
      Safe env (.send name (.literal (.pid 0)) (.literal message) :: rest)
  | receive (env name expected rest) : (∀ selected, Safe ((name, selected) :: env) rest) →
      Safe env (.receive name (.equals (.literal expected)) :: rest)

@[expose] public def SafeState : LocalState → Prop
  | .live env code _ _ => Safe env code
  | .stopped .. => True

/-- Safety implies the syntactic boundary of the forward theorem. -/
public theorem Safe.supported {env : Env} {code : List Instruction} (safe : Safe env code) : Supported code := by
  induction safe with
  | returnValue => exact .returnValue _
  | self _ name rest _ ih => exact .self name rest ih
  | send _ name message rest _ ih => exact .send name message rest ih
  | receive _ name expected rest _ ih => exact .receive name expected rest (ih (.atom ""))

/-- All successful reference fragment steps preserve the continuation safety
invariant; a delivered message is accounted for by the receive premise. -/
public theorem FragmentStep.safe {first last : LocalState} {action : ConcurrentMachine.Event}
    (step : FragmentStep first action last) (safe : SafeState first) : SafeState last := by
  cases step with
  | self env name rest queue mailbox => cases safe with | self _ _ _ tail => exact tail
  | send env name rest queue mailbox message => cases safe with | send _ _ _ _ tail => exact tail
  | handle => exact safe
  | receive env name rest queue mailbox expected selected remaining found =>
    cases safe with | receive _ _ _ _ tail => exact tail selected
  | returnValue => trivial

/-- For a canonical root task, global successors contain only that task's own
or signal-handling transitions. No timers, exit phases, parked monitors or
persistent updates exist in this state. -/
public theorem root_successors (queue mailbox : List Value) (computation : Lynx.Result Lynx.Term) :
    (Lynx.Concurrent.Config.running (state queue mailbox) [([], Task.root computation)] none false).successors =
      ((Task.root computation).transitions (state queue mailbox) []).map
        (fun transition => (transition.event, transition.apply [] [] none false)) := by
  simp [Config.successors, splits, State.phases, State.exitLinks, State.phase,
    State.process, State.record, state, record, State.firing, firstOfEach, Task.unparks,
    Task.root]
/-- Every global step from a canonical root state comes from that root's own
instruction or from handling its oldest pending signal. -/
public theorem root_step_cases (queue mailbox : List Value) (computation : Lynx.Result Lynx.Term)
    (action : Lynx.Concurrent.Event) (target : Lynx.Concurrent.Config Lynx.Term)
    (step : Step (.running (state queue mailbox) [([], Task.root computation)] none false) action target) :
    ∃ transition : Transition Lynx.Term,
      (transition ∈ (Task.root computation).own (state queue mailbox) [] ∨
       transition ∈ (Task.root computation).handle (state queue mailbox) []) ∧
      transition.event = action ∧ transition.apply [] [] none false = target := by
  rw [Step, root_successors] at step
  simp only [List.mem_map] at step
  obtain ⟨transition, member, equal⟩ := step
  have membership : transition ∈ (Task.root computation).own (state queue mailbox) [] ∨
      transition ∈ (Task.root computation).handle (state queue mailbox) [] := by
    simpa [Task.transitions, Task.choices, Task.root] using member
  exact ⟨transition, membership, congrArg Prod.fst equal, congrArg Prod.snd equal⟩

/-- Every actual step from a safe canonical live state is reflected by a
supported reference transition, preserving the compiled continuation. -/
public theorem step_reverse (env : Env) (code : List Instruction) (queue mailbox : List Value)
    (safe : Safe env code) (actualEvent : Lynx.Concurrent.Event) (target : Lynx.Concurrent.Config Lynx.Term)
    (step : Step (runtime (.live env code queue mailbox)) actualEvent target) :
    ∃ referenceEvent next,
      FragmentStep (.live env code queue mailbox) referenceEvent next ∧
      event referenceEvent = actualEvent ∧ runtime next = target ∧ SafeState next := by
  obtain ⟨transition, ownOrHandle, eventEq, stateEq⟩ :=
    root_step_cases queue mailbox (compile code env) actualEvent target step
  rcases ownOrHandle with ownChoice | handleChoice
  · cases safe with
    | self env name rest tail =>
      simp only [compile, Task.own, Task.root, List.mem_singleton] at ownChoice
      subst transition
      refine ⟨.self 0, .live ((name, .pid 0) :: env) rest queue mailbox, .self .., ?_, ?_, tail⟩
      · simpa [event] using eventEq
      · simpa [runtime, Transition.apply, normalize_state, Task.root] using stateEq
    | send env name message rest tail =>
      rw [show compile (.send name (.literal (.pid 0)) (.literal message) :: rest) env =
        .send [] (term message) (compile rest ((name, message) :: env)) by rfl,
        self_send_task] at ownChoice
      simp only [List.mem_singleton] at ownChoice
      subst transition
      refine ⟨.send 0 0 message, .live ((name, message) :: env) rest (queue ++ [message]) mailbox,
        .send .., ?_, ?_, tail⟩
      · simpa [event] using eventEq
      · simpa [runtime, Transition.apply, self_send_state, normalize_state] using stateEq
    | receive env name expected rest tail =>
      let next : Option Value → Lynx.Result Lynx.Term := fun received =>
        match received with
        | some value => compile rest ((name, value) :: env)
        | none => .error .exhausted
      cases found : select (fun value => value == expected) mailbox with
      | none =>
        have empty := (receive_wait_preserved env name rest queue mailbox expected found next).2
        change transition ∈ (Task.root (.receive .infinity
          (fun _ => selector (fun value => value == expected)) next)).own (state queue mailbox) [] at ownChoice
        rw [empty] at ownChoice
        simp at ownChoice
      | some pair =>
        rcases pair with ⟨selected, remaining⟩
        change transition ∈ (Task.root (.receive .infinity
          (fun _ => selector (fun value => value == expected)) next)).own (state queue mailbox) [] at ownChoice
        rw [receive_task (fun value => value == expected) queue mailbox selected remaining found next] at ownChoice
        simp only [List.mem_singleton] at ownChoice
        subst transition
        refine ⟨.receive 0 selected, .live ((name, selected) :: env) rest queue remaining,
          .receive _ _ _ _ _ _ _ _ found, ?_, ?_, tail selected⟩
        · simpa [event] using eventEq
        · simpa [runtime, next, Transition.apply, normalize_state] using stateEq
    | returnValue env expression result found =>
      change transition ∈ (Task.root (match value env expression with
        | some value => .ok (term value) | none => .error .exhausted)).own (state queue mailbox) [] at ownChoice
      rw [found] at ownChoice
      simp only [Task.own, Task.root, List.mem_singleton] at ownChoice
      subst transition
      refine ⟨.exit 0 result, .stopped env queue mailbox result, .returnValue _ _ _ _ _ found, ?_, ?_, trivial⟩
      · simpa [event, Task.returned, Task.ended] using eventEq
      · simpa [runtime, returned] using stateEq
  · cases queue with
    | nil => simp [Task.handle, State.process, State.record, state, record] at handleChoice
    | cons message queue =>
      rw [handle_task queue mailbox message (compile code env)] at handleChoice
      simp only [List.mem_singleton] at handleChoice
      subst transition
      refine ⟨.handle 0 0 message, .live env code queue (mailbox ++ [message]), .handle .., ?_, ?_, safe⟩
      · simpa [event] using eventEq
      · simpa [runtime, Transition.apply, normalize_state] using stateEq

/-- Every finite actual run from a safe related state is reflected by a
fragment run with the same mapped trace and a safe related final state. -/
public theorem run_reverse {first last : Lynx.Concurrent.Config Lynx.Term}
    {actualEvents : List Lynx.Concurrent.Event} (run : Run first actualEvents last) :
    ∀ logical, runtime logical = first → SafeState logical →
      ∃ referenceEvents final, actualEvents = referenceEvents.map event ∧
        FragmentRun logical referenceEvents final ∧ runtime final = last ∧ SafeState final := by
  induction run with
  | refl =>
    intro logical equal safe
    exact ⟨[], logical, rfl, .refl logical, equal, safe⟩
  | step actualStep _ ih =>
    intro logical equal safe
    cases logical with
    | live env code queue mailbox =>
      rw [← equal] at actualStep
      obtain ⟨referenceEvent, middle, fragment, eventEq, runtimeEq, middleSafe⟩ :=
        step_reverse env code queue mailbox safe _ _ actualStep
      obtain ⟨events, final, traceEq, rest, finalEq, finalSafe⟩ := ih middle runtimeEq middleSafe
      refine ⟨referenceEvent :: events, final, ?_, .step fragment rest, finalEq, finalSafe⟩
      simp only [List.map_cons]
      rw [← eventEq, traceEq]
    | stopped env queue mailbox result =>
      rw [← equal] at actualStep
      have none := (returned_terminal queue mailbox result).successors_eq_nil
      simp [runtime, Step, none] at actualStep


/-- Bootstrapping a closed self-send takes exactly one scheduler step, with
no reference instruction consumed. This is the stuttering boundary before the
canonical-state simulation begins. -/
public theorem start_send_successors (name : String) (message : Value) (rest : List Instruction) :
    (Lynx.Concurrent.Config.start {} (compile (.send name (.literal (.pid 0))
      (.literal message) :: rest) []) (fun _ _ => 0)).successors =
      [(.internal [], runtime (.live [] (.send name (.literal (.pid 0))
        (.literal message) :: rest) [] []))] := by
  simp [compile, runtime, Config.successors, isRequest, initial_state]

/-- A safe live runtime is stuck exactly when the reference machine has no
successful choice. Unsupported branches are deliberately not counted as steps. -/
public theorem deadlock_iff_no_reference_step (env : Env) (code : List Instruction)
    (queue mailbox : List Value) (safe : Safe env code) :
    (runtime (.live env code queue mailbox)).successors = [] ↔
      ∀ action target, Lynx.Shen.ConcurrentReference.Branch.step action target ∉ choices (reference (.live env code queue mailbox)) := by
  constructor
  · intro stuck action target member
    obtain ⟨next, fragment, _, _⟩ := oracle_step_complete env code queue mailbox safe.supported action target member
    have actual := (step_forward fragment).2
    simp [Step, stuck] at actual
  · intro none
    cases found : (runtime (.live env code queue mailbox)).successors with
    | nil => rfl
    | cons first rest =>
      rcases first with ⟨action, target⟩
      have actual : Step (runtime (.live env code queue mailbox)) action target := by
        rw [Step, found]
        simp
      obtain ⟨referenceEvent, next, fragment, _, _, _⟩ := step_reverse env code queue mailbox safe action target actual
      have referenceStep := (step_forward fragment).1
      exact False.elim (none _ _ referenceStep)

/-- Every terminal actual run from a safe fragment either returns a represented
value or is blocked. In particular it cannot silently become an Erlang error. -/
public theorem terminal_outcome {initial : LocalState} (safe : SafeState initial)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Outcome Lynx.Term} (run : Run (runtime initial) events last)
    (terminal : Terminal last outcome) :
    outcome = .deadlock ∨ ∃ result, outcome = .ok (term result) := by
  obtain ⟨_, final, _, _, equal, _⟩ := run_reverse run initial rfl safe
  have result := terminal.outcome_eq
  rw [← equal] at result
  cases final with
  | live env code queue mailbox =>
    left
    simpa [runtime, Config.outcome] using result.symm
  | stopped env queue mailbox value =>
    right
    refine ⟨value, ?_⟩
    have returned := (returned_terminal queue mailbox value).outcome_eq
    exact result.symm.trans returned

/-- If all reflected returns satisfy a property and deadlock is excluded, every
actual terminal run satisfies the property. This does not assert either premise
for arbitrary Core programs or connect the fragment to certificate acceptance. -/
public theorem universal_return {initial : LocalState} (safe : SafeState initial)
    (property : Value → Prop)
    (returns : ∀ events env queue mailbox value,
      FragmentRun initial events (.stopped env queue mailbox value) → property value)
    (noDeadlock : ∀ events last, Run (runtime initial) events last → ¬ Terminal last .deadlock)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Outcome Lynx.Term} (run : Run (runtime initial) events last)
    (terminal : Terminal last outcome) :
    ∃ value, outcome = .ok (term value) ∧ property value := by
  obtain ⟨referenceEvents, final, _, reflected, equal, _⟩ := run_reverse run initial rfl safe
  have result := terminal.outcome_eq
  rw [← equal] at result
  cases final with
  | live env code queue mailbox =>
    have dead : outcome = .deadlock := by simpa [runtime, Config.outcome] using result.symm
    subst outcome
    exact False.elim (noDeadlock events last run terminal)
  | stopped env queue mailbox value =>
    have returned := (returned_terminal queue mailbox value).outcome_eq
    exact ⟨value, result.symm.trans returned, returns referenceEvents env queue mailbox value reflected⟩

/-- Fragment transitions cannot continue forever: each is an actual Lynx
transition, whose relation is well-founded. -/
public theorem fragment_terminates :
    WellFounded (fun next first : LocalState => ∃ action, FragmentStep first action next) := by
  apply Subrelation.wf _ (InvImage.wf runtime Config.terminates)
  intro next first step
  obtain ⟨action, fragment⟩ := step
  exact ⟨event action, (step_forward fragment).2⟩

end Lynx.Shen.SingleRootSafety
