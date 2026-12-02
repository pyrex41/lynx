module

public import Lynx.Shen.ConcurrentRefinement

/-! A compositional forward simulation for a deliberately restricted, closed
single-root reference fragment. Supported programs use `self`, literal sends
to the root, literal exact-value infinite receives, and a final return of a
literal or bound variable. A successful receive or return requires its value
to be available. The completeness theorem covers successful reference steps;
unsupported branches and deadlocks are not treated as successful steps.

Every finite oracle run from a supported state lifts to a runtime run, and a
finished oracle state lifts to a runtime terminal result. Closed startup is
proved for programs beginning with a literal self-send, or `self` followed by
such a send. This does not establish that all oracle schedules terminate, a
reverse runtime-to-oracle simulation, Core compilation or lexical capture,
Shen executable correspondence, spawn/multiple PID behavior, exceptions,
timeouts, or certificate acceptance. -/

namespace Lynx.Shen.SingleRootSimulation

open Lynx.Concurrent
open Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.ConcurrentMachine

public abbrev Env := List (String × Value)

/-- Turn the supported reference instruction sequence into actual `Result`
continuations. Unsupported or unbound operations are represented as exhausted;
the simulation below only relates the explicitly enumerated supported steps. -/
@[expose] public def compile : List Instruction → Env → Lynx.Result Lynx.Term
  | .self name :: rest, env =>
    .get fun _ => compile rest ((name, .pid 0) :: env)
  | .send name (.literal (.pid 0)) (.literal message) :: rest, env =>
    .send [] (term message) (compile rest ((name, message) :: env))
  | .receive name (.equals (.literal expected)) :: rest, env =>
    .receive .infinity (fun _ => selector (fun message => message == expected)) fun received =>
      match received with
      | some value => compile rest ((name, value) :: env)
      | none => .error .exhausted
  | [.returnValue expression], env =>
    match value env expression with
    | some result => .ok (term result)
    | none => .error .exhausted
  | _, _ => .error .exhausted

/-- A logical reference state remembers local bindings, pending code, ordered
signals and mailbox messages. A stopped process retains its old queues in the
reference machine, while Lynx termination discards them. -/
public inductive LocalState where
  | live (env : Env) (code : List Instruction) (queue mailbox : List Value)
  | stopped (env : Env) (queue mailbox : List Value) (result : Value)

/-- The concrete reference configuration of a logical state. -/
@[expose] public def reference : LocalState → ConcurrentMachine.Config
  | .live env code queue mailbox => machine env code queue mailbox
  | .stopped env queue mailbox result =>
    ⟨1, [⟨0, env, [], queue.map (fun value => (0, value)), mailbox, .done result⟩]⟩

/-- The exact post-return runtime configuration produced by the actual Lynx
transition. Keeping the computed termination state avoids assuming away
signals or normalization. -/
@[expose] public def returned (queue mailbox : List Value) (result : Value) : Lynx.Concurrent.Config Lynx.Term :=
  let transition : Transition Lynx.Term :=
    Task.returned some (.exit [] (.atom "normal")) (state queue mailbox) [] (.atom "normal") (.ok (term result))
  transition.apply [] [] none false

/-- The actual runtime configuration, with the continuation derived from the
reference instruction sequence and its lexical environment. -/
@[expose] public def runtime : LocalState → Lynx.Concurrent.Config Lynx.Term
  | .live env code queue mailbox =>
    .running (state queue mailbox) [([], Task.root (compile code env))] none false
  | .stopped _ queue mailbox result => returned queue mailbox result

/-- Relates control and local bindings as well as PID, queue, and mailbox. -/
@[expose] public def Related (ref : ConcurrentMachine.Config) (actual : Lynx.Concurrent.Config Lynx.Term) : Prop :=
  ∃ logical, reference logical = ref ∧ runtime logical = actual

/-- A transition in the supported single-root fragment. It includes a separate
FIFO signal handling step, even while another instruction is enabled. -/
public inductive FragmentStep : LocalState → ConcurrentMachine.Event → LocalState → Prop where
  | self (env name rest queue mailbox) :
      FragmentStep (.live env (.self name :: rest) queue mailbox) (.self 0)
        (.live ((name, .pid 0) :: env) rest queue mailbox)
  | send (env name rest queue mailbox message) :
      FragmentStep (.live env (.send name (.literal (.pid 0)) (.literal message) :: rest) queue mailbox)
        (.send 0 0 message) (.live ((name, message) :: env) rest (queue ++ [message]) mailbox)
  | handle (env code queue mailbox message) :
      FragmentStep (.live env code (message :: queue) mailbox) (.handle 0 0 message)
        (.live env code queue (mailbox ++ [message]))
  | receive (env name rest queue mailbox expected selected remaining)
      (found : select (fun value => value == expected) mailbox = some (selected, remaining)) :
      FragmentStep (.live env (.receive name (.equals (.literal expected)) :: rest) queue mailbox)
        (.receive 0 selected) (.live ((name, selected) :: env) rest queue remaining)
  | returnValue (env queue mailbox expression result) (found : value env expression = some result) :
      FragmentStep (.live env [.returnValue expression] queue mailbox) (.exit 0 result)
        (.stopped env queue mailbox result)

/-- Translate supported fragment events to the runtime event vocabulary.
Spawn and builtin cases are placeholders: no fragment transition uses them. -/
@[expose] public def event : ConcurrentMachine.Event → Lynx.Concurrent.Event
  | .self _ => .internal []
  | .send _ _ message => .send [] [] (term message)
  | .handle _ _ message => .handle [] ⟨[], .message (term message)⟩
  | .receive _ message => .receive [] (term message)
  | .exit _ _ => .exit [] (.atom "normal")
  | .spawn _ _ | .builtin _ => .internal []

/-- Returning in the reference machine corresponds to the actual root
termination step, including its cleanup and normalization. -/
public theorem return_preserved (env : Env) (queue mailbox : List Value)
    (expression : Expr) (result : Value) (found : value env expression = some result) :
    Lynx.Shen.ConcurrentReference.Branch.step (.exit 0 result)
        (reference (.stopped env queue mailbox result)) ∈
      ConcurrentMachine.choices (reference (.live env [.returnValue expression] queue mailbox)) ∧
    Step (runtime (.live env [.returnValue expression] queue mailbox)) (.exit [] (.atom "normal"))
      (runtime (.stopped env queue mailbox result)) := by
  constructor
  · apply reference_own_choice env [.returnValue expression] queue mailbox
    simp [ConcurrentMachine.own, found, ConcurrentMachine.update, ConcurrentMachine.replace,
      reference, machine, process]
  · let transition : Transition Lynx.Term :=
      Task.returned some (.exit [] (.atom "normal")) (state queue mailbox) [] (.atom "normal") (.ok (term result))
    have enabled : transition ∈ (Task.root (.ok (term result))).transitions (state queue mailbox) [] := by
      simp [Task.transitions, Task.own, Task.root, transition]
    have step := root_task_step (state queue mailbox) (Task.root (.ok (term result))) transition enabled
    have eventEq : transition.event = .exit [] (.atom "normal") := rfl
    rw [eventEq] at step
    simpa [runtime, compile, found, returned, transition] using step

/-- Each supported reference transition is enabled by the actual reference
oracle and simulated by one real global `Lynx.Concurrent.Step`. -/
public theorem step_forward {first last : LocalState} {action : ConcurrentMachine.Event}
    (step : FragmentStep first action last) :
    Lynx.Shen.ConcurrentReference.Branch.step action (reference last) ∈
        ConcurrentMachine.choices (reference first) ∧
      Step (runtime first) (event action) (runtime last) := by
  cases step with
  | self env name rest queue mailbox =>
    have both := self_global env name rest queue mailbox (fun _ => compile rest ((name, .pid 0) :: env))
    simpa [reference, runtime, compile, event] using And.intro both.1 both.2.2
  | send env name rest queue mailbox message =>
    have both := self_send_global env name rest queue mailbox message (compile rest ((name, message) :: env))
    simpa [reference, runtime, compile, event] using And.intro both.1 both.2.2
  | handle env code queue mailbox message =>
    have both := handle_global env code queue mailbox message (compile code env)
    simpa [reference, runtime, event] using And.intro both.1 both.2.2
  | receive env name rest queue mailbox expected selected remaining found =>
    let next : Option Value → Lynx.Result Lynx.Term := fun received =>
      match received with
      | some value => compile rest ((name, value) :: env)
      | none => .error .exhausted
    have both := receive_global env name rest queue mailbox expected selected remaining found next
    simpa [reference, runtime, compile, event, next] using And.intro both.1 both.2.2
  | returnValue env queue mailbox expression result found =>
    simpa [event] using return_preserved env queue mailbox expression result found
/-- Syntactic boundary of the reference fragment. Literal self destinations and
literal exact-value selectors avoid assuming a connection to Core lowering. -/
public inductive Supported : List Instruction → Prop where
  | returnValue (expression) : Supported [.returnValue expression]
  | self (name rest) : Supported rest → Supported (.self name :: rest)
  | send (name message rest) : Supported rest →
      Supported (.send name (.literal (.pid 0)) (.literal message) :: rest)
  | receive (name expected rest) : Supported rest →
      Supported (.receive name (.equals (.literal expected)) :: rest)

@[expose] public def SupportedState : LocalState → Prop
  | .live _ code _ _ => Supported code
  | .stopped .. => True

/-- Every concrete-reference transition from a supported live program is one
of the fragment rules. Unsupported branches are not successful transitions. -/
public theorem oracle_step_complete (env : Env) (code : List Instruction) (queue mailbox : List Value)
    (supported : Supported code) (action : ConcurrentMachine.Event) (target : ConcurrentMachine.Config)
    (choice : Lynx.Shen.ConcurrentReference.Branch.step action target ∈
      ConcurrentMachine.choices (reference (.live env code queue mailbox))) :
    ∃ next, FragmentStep (.live env code queue mailbox) action next ∧
      reference next = target ∧ SupportedState next := by
  have casesChoice : Lynx.Shen.ConcurrentReference.Branch.step action target ∈
      ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox) ∨
      Lynx.Shen.ConcurrentReference.Branch.step action target ∈
      ConcurrentMachine.handle (machine env code queue mailbox) (process env code queue mailbox) := by
    simpa [reference, ConcurrentMachine.choices, machine] using choice
  rcases casesChoice with ownChoice | handleChoice
  · cases supported with
    | self name rest restSupported =>
      rw [(self_preserved env name rest queue mailbox (fun _ => .ok (.atom "unused"))).1] at ownChoice
      simp only [List.mem_singleton, Lynx.Shen.ConcurrentReference.Branch.step.injEq] at ownChoice
      obtain ⟨rfl, rfl⟩ := ownChoice
      exact ⟨.live ((name, .pid 0) :: env) rest queue mailbox, .self .., rfl, restSupported⟩
    | send name message rest restSupported =>
      rw [self_send_reference env name rest queue mailbox message] at ownChoice
      simp only [List.mem_singleton, Lynx.Shen.ConcurrentReference.Branch.step.injEq] at ownChoice
      obtain ⟨rfl, rfl⟩ := ownChoice
      exact ⟨.live ((name, message) :: env) rest (queue ++ [message]) mailbox, .send .., rfl, restSupported⟩
    | receive name expected rest restSupported =>
      cases found : select (fun value => value == expected) mailbox with
      | none =>
        have noneOwn := (receive_wait_preserved env name rest queue mailbox expected found (fun _ => .ok (.atom "unused"))).1
        rw [noneOwn] at ownChoice
        simp at ownChoice
      | some pair =>
        rcases pair with ⟨selected, remaining⟩
        rw [receive_reference env name rest queue mailbox expected selected remaining found] at ownChoice
        simp only [List.mem_singleton, Lynx.Shen.ConcurrentReference.Branch.step.injEq] at ownChoice
        obtain ⟨rfl, rfl⟩ := ownChoice
        exact ⟨.live ((name, selected) :: env) rest queue remaining, .receive _ _ _ _ _ _ _ _ found,
          rfl, restSupported⟩
    | returnValue expression =>
      cases found : value env expression with
      | none =>
        simp [ConcurrentMachine.own, process, found] at ownChoice
      | some result =>
        have ownEq : ConcurrentMachine.own (machine env [.returnValue expression] queue mailbox)
            (process env [.returnValue expression] queue mailbox) =
          [.step (.exit 0 result) (reference (.stopped env queue mailbox result))] := by
            simp [ConcurrentMachine.own, ConcurrentMachine.update, ConcurrentMachine.replace,
              machine, process, reference, found]
        rw [ownEq] at ownChoice
        simp only [List.mem_singleton, Lynx.Shen.ConcurrentReference.Branch.step.injEq] at ownChoice
        obtain ⟨rfl, rfl⟩ := ownChoice
        exact ⟨.stopped env queue mailbox result, .returnValue _ _ _ _ _ found, rfl, trivial⟩
  · cases queue with
    | nil => simp [ConcurrentMachine.handle, process] at handleChoice
    | cons message remaining =>
      rw [handle_reference env code remaining mailbox message] at handleChoice
      simp only [List.mem_singleton, Lynx.Shen.ConcurrentReference.Branch.step.injEq] at handleChoice
      obtain ⟨rfl, rfl⟩ := handleChoice
      exact ⟨.live env code remaining (mailbox ++ [message]), .handle .., rfl, supported⟩

/-- A finite run in the explicit supported fragment. -/
public inductive FragmentRun : LocalState → List ConcurrentMachine.Event → LocalState → Prop where
  | refl (logical : LocalState) : FragmentRun logical [] logical
  | step : FragmentStep first action next → FragmentRun next actions last →
      FragmentRun first (action :: actions) last

/-- Forward simulation composes for any finite fragment run, preserving the
exact event mapping, compiled continuations, environment and final relation. -/
public theorem run_forward {first last : LocalState} {actions : List ConcurrentMachine.Event}
    (run : FragmentRun first actions last) :
    ReferenceRun (reference first) actions (reference last) ∧
      Run (runtime first) (actions.map event) (runtime last) ∧
      Related (reference last) (runtime last) := by
  induction run with
  | refl _ => exact ⟨.refl, .refl, ⟨_, rfl, rfl⟩⟩
  | step firstStep _ ih =>
    have next := step_forward firstStep
    exact ⟨.step next.1 ih.1, .step next.2 ih.2.1, ih.2.2⟩

/-- Every finite reference-oracle run from this syntactic fragment has a
corresponding fragment derivation, including all enabled signal interleavings. -/
public theorem oracle_run_complete {first last : ConcurrentMachine.Config}
    {actions : List ConcurrentMachine.Event} (run : ReferenceRun first actions last) :
    ∀ logical, reference logical = first → SupportedState logical →
      ∃ final, reference final = last ∧ FragmentRun logical actions final ∧ SupportedState final := by
  induction run with
  | refl =>
    intro logical equal supported
    exact ⟨logical, equal, .refl logical, supported⟩
  | step choice _ ih =>
    intro logical equal supported
    cases logical with
    | live env code queue mailbox =>
      rw [← equal] at choice
      obtain ⟨middle, fragment, middleEq, middleSupported⟩ :=
        oracle_step_complete env code queue mailbox supported _ _ choice
      obtain ⟨final, finalEq, rest, finalSupported⟩ := ih middle middleEq middleSupported
      exact ⟨final, finalEq, .step fragment rest, finalSupported⟩
    | stopped env queue mailbox result =>
      rw [← equal] at choice
      simp [reference, ConcurrentMachine.choices, ConcurrentMachine.own,
        ConcurrentMachine.handle] at choice

/-- Every finite reference-oracle run from a supported state lifts to an actual
Lynx run with the mapped trace and an exactly related final continuation. -/
public theorem oracle_run_forward {first last : ConcurrentMachine.Config}
    {actions : List ConcurrentMachine.Event} (run : ReferenceRun first actions last)
    (logical : LocalState) (equal : reference logical = first) (supported : SupportedState logical) :
    ∃ final, reference final = last ∧
      Run (runtime logical) (actions.map event) (runtime final) ∧
      Related last (runtime final) ∧ SupportedState final := by
  obtain ⟨final, finalEq, fragment, finalSupported⟩ := oracle_run_complete run logical equal supported
  have simulated := run_forward fragment
  refine ⟨final, finalEq, simulated.2.1, ?_, finalSupported⟩
  rw [← finalEq]
  exact simulated.2.2

/-- A completed reference process and its actual runtime continuation agree on
the successful result. -/
public theorem returned_outcome (queue mailbox : List Value) (result : Value) :
    (returned queue mailbox result).outcome = .ok (term result) := by
  rfl

/-- After the root returns in this fragment, all messages are discarded and
the runtime has no enabled steps. -/
public theorem returned_terminal (queue mailbox : List Value) (result : Value) :
    Terminal (returned queue mailbox result) (.ok (term result)) := by
  apply Terminal.stuck
  simp [returned, Transition.apply, Task.returned, Task.ended, State.publishRecorded,
    State.terminate, State.normalize, State.keepsRecord, State.normalizeRecord,
    ProcessState.finished, State.answersEntry, State.process, State.record, State.set,
    insertRecord, Kernel.insertSorted_eq, insertSorted, Config.successors, splits,
    State.firing, firstOfEach, state, record]

/-- If an oracle run reaches a finished single-root configuration, the
corresponding runtime run reaches an actual terminal successful result. -/
public theorem oracle_terminal_forward {first last : ConcurrentMachine.Config}
    {actions : List ConcurrentMachine.Event} (run : ReferenceRun first actions last)
    (logical : LocalState) (equal : reference logical = first) (supported : SupportedState logical)
    (finished : ConcurrentMachine.finished last = true) :
    ∃ env queue mailbox result,
      reference (.stopped env queue mailbox result) = last ∧
      Run (runtime logical) (actions.map event) (runtime (.stopped env queue mailbox result)) ∧
      Related last (runtime (.stopped env queue mailbox result)) ∧
      Terminal (runtime (.stopped env queue mailbox result)) (.ok (term result)) := by
  obtain ⟨final, finalEq, actualRun, related, _⟩ := oracle_run_forward run logical equal supported
  cases final with
  | live env code queue mailbox =>
    rw [← finalEq] at finished
    simp [reference, machine, process, ConcurrentMachine.finished] at finished
  | stopped env queue mailbox result =>
    exact ⟨env, queue, mailbox, result, finalEq, actualRun, related,
      returned_terminal queue mailbox result⟩

/-- A fresh runtime may start with a self-send whose lexical environment is
already represented in the compiled continuation. -/
public theorem start_send_terminal (env : Env) (name : String) (message : Value) (rest : List Instruction)
    (restSupported : Supported rest) (last : ConcurrentMachine.Config)
    (actions : List ConcurrentMachine.Event)
    (run : ReferenceRun
      (reference (.live env (.send name (.literal (.pid 0)) (.literal message) :: rest) [] [])) actions last)
    (finished : ConcurrentMachine.finished last = true) :
    ∃ finalEnv queue mailbox result,
      reference (.stopped finalEnv queue mailbox result) = last ∧
      Run (.start {} (.send [] (term message) (compile rest ((name, message) :: env))) (fun _ _ => 0))
        (.internal [] :: actions.map event) (runtime (.stopped finalEnv queue mailbox result)) ∧
      Related last (runtime (.stopped finalEnv queue mailbox result)) ∧
      Terminal (runtime (.stopped finalEnv queue mailbox result)) (.ok (term result)) := by
  obtain ⟨finalEnv, queue, mailbox, result, finalEq, actualRun, related, terminal⟩ :=
    oracle_terminal_forward run (.live env (.send name (.literal (.pid 0)) (.literal message) :: rest) [] [])
      rfl (Supported.send name message rest restSupported) finished
  exact ⟨finalEnv, queue, mailbox, result, finalEq,
    .step (start_self_send message (compile rest ((name, message) :: env))) actualRun, related, terminal⟩

/-- An empty-queue reference program beginning with `self` has exactly that
one initial transition. -/
public theorem initial_self_choice (name : String) (rest : List Instruction)
    (action : ConcurrentMachine.Event) (target : ConcurrentMachine.Config)
    (choice : Lynx.Shen.ConcurrentReference.Branch.step action target ∈
      ConcurrentMachine.choices (reference (.live [] (.self name :: rest) [] []))) :
    action = .self 0 ∧ target = reference (.live [(name, .pid 0)] rest [] []) := by
  simpa [reference, ConcurrentMachine.choices, ConcurrentMachine.own, ConcurrentMachine.handle,
    ConcurrentMachine.update, ConcurrentMachine.replace, machine, process] using choice

/-- A closed program starting with `self` and then a literal self-send lifts
every finished reference run, including the runtime's additional scheduler
startup step after the `self` read. -/
public theorem closed_self_send_terminal (selfName sendName : String) (message : Value)
    (rest : List Instruction) (restSupported : Supported rest)
    (last : ConcurrentMachine.Config) (actions : List ConcurrentMachine.Event)
    (run : ReferenceRun
      (reference (.live [] (.self selfName :: .send sendName (.literal (.pid 0)) (.literal message) :: rest) [] []))
      actions last) (finished : ConcurrentMachine.finished last = true) :
    ∃ tail env queue mailbox result,
      actions = .self 0 :: tail ∧ reference (.stopped env queue mailbox result) = last ∧
      Run (.start {} (compile (.self selfName :: .send sendName (.literal (.pid 0)) (.literal message) :: rest) [])
        (fun _ _ => 0)) (.internal [] :: .internal [] :: tail.map event)
        (runtime (.stopped env queue mailbox result)) ∧
      Related last (runtime (.stopped env queue mailbox result)) ∧
      Terminal (runtime (.stopped env queue mailbox result)) (.ok (term result)) := by
  cases run with
  | refl =>
    simp [reference, machine, process, ConcurrentMachine.finished] at finished
  | step choice tailRun =>
    have first := initial_self_choice selfName
      (.send sendName (.literal (.pid 0)) (.literal message) :: rest) _ _ choice
    obtain ⟨rfl, rfl⟩ := first
    obtain ⟨env, queue, mailbox, result, finalEq, actualRun, related, terminal⟩ :=
      start_send_terminal [(selfName, .pid 0)] sendName message rest restSupported _ _ tailRun finished
    refine ⟨_, env, queue, mailbox, result, rfl, finalEq, ?_, related, terminal⟩
    apply Run.step (show Step
      (.start {} (.get (fun _ => .send [] (term message)
        (compile rest ((sendName, message) :: [(selfName, .pid 0)])))) (fun _ _ => 0))
      (.internal [])
      (.start {} (.send [] (term message) (compile rest ((sendName, message) :: [(selfName, .pid 0)])))
        (fun _ _ => 0)) by simp [Step, Config.successors])
    exact actualRun

/-- From a fresh runtime, every finished oracle run of a closed supported
program beginning with self-send has a corresponding actual terminal Lynx run.
The initial scheduler event is explicit; no coverage of other startup shapes is
claimed. -/
public theorem closed_oracle_send_terminal (name : String) (message : Value) (rest : List Instruction)
    (restSupported : Supported rest) (last : ConcurrentMachine.Config)
    (actions : List ConcurrentMachine.Event)
    (run : ReferenceRun
      (reference (.live [] (.send name (.literal (.pid 0)) (.literal message) :: rest) [] [])) actions last)
    (finished : ConcurrentMachine.finished last = true) :
    ∃ env queue mailbox result,
      reference (.stopped env queue mailbox result) = last ∧
      Run (.start {} (.send [] (term message) (compile rest [(name, message)])) (fun _ _ => 0))
        (.internal [] :: actions.map event) (runtime (.stopped env queue mailbox result)) ∧
      Related last (runtime (.stopped env queue mailbox result)) ∧
      Terminal (runtime (.stopped env queue mailbox result)) (.ok (term result)) := by
  obtain ⟨env, queue, mailbox, result, finalEq, actualRun, related, terminal⟩ :=
    oracle_terminal_forward run (.live [] (.send name (.literal (.pid 0)) (.literal message) :: rest) [] [])
      rfl (Supported.send name message rest restSupported) finished
  exact ⟨env, queue, mailbox, result, finalEq,
    .step (start_self_send message (compile rest [(name, message)])) actualRun, related, terminal⟩

/-- For a closed program whose first instruction sends to the root, every
supported finite reference run lifts from a fresh Lynx start; the runtime adds
its initial scheduler transition before the mapped fragment events. -/
public theorem closed_send_run (name : String) (message : Value) (rest : List Instruction)
    (finalEnv : Env) (queue mailbox : List Value) (result : Value)
    (actions : List ConcurrentMachine.Event)
    (run : FragmentRun (.live [] (.send name (.literal (.pid 0)) (.literal message) :: rest) [] [])
      actions (.stopped finalEnv queue mailbox result)) :
    let next := compile rest [(name, message)]
    ReferenceRun (reference (.live [] (.send name (.literal (.pid 0)) (.literal message) :: rest) [] []))
        actions (reference (.stopped finalEnv queue mailbox result)) ∧
      Run (.start {} (.send [] (term message) next) (fun _ _ => 0))
        (.internal [] :: actions.map event) (runtime (.stopped finalEnv queue mailbox result)) ∧
      Related (reference (.stopped finalEnv queue mailbox result))
        (runtime (.stopped finalEnv queue mailbox result)) ∧
      Terminal (runtime (.stopped finalEnv queue mailbox result)) (.ok (term result)) := by
  have simulated := run_forward run
  exact ⟨simulated.1, .step (start_self_send message (compile rest [(name, message)])) simulated.2.1,
    simulated.2.2, returned_terminal queue mailbox result⟩

end Lynx.Shen.SingleRootSimulation
