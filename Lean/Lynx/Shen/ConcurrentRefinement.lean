module

public import Lynx.Shen.ConcurrentMachine
public import Lynx.Concurrent

/-! A restricted bridge from the concrete Shen reference machine to the actual
Lynx labelled transition system. The relation covers one live root, ordinary
self-originated messages and representable terms; it relates process records,
not local environments or executable continuations.

No whole-run simulation is claimed. Remaining work includes a relation on
translated Core control, lexical environments and continuations; spawn and a
fresh PID bijection; multiple processes, signals, termination, and timeout
behavior; coverage of all enabled runtime choices in both directions; and a
checked connection from the Shen executable and adapter to the reference
oracle. Universal and reaches acceptance also need explicit terminal,
deadlock and budget obligations. None of these paths is enabled here. -/

namespace Lynx.Shen.ConcurrentRefinement

open Lynx.Concurrent

/-- The root has PID `[]` in Lynx; positive reference IDs use singleton paths.
Only the root is live in the transition results proved below. -/
@[expose] public def pid (id : Nat) : Lynx.PID :=
  if id == 0 then [] else [id]

@[expose] public def term : ConcurrentMachine.Value → Lynx.Term
  | .atom name => .atom name
  | .integer n => .integer n
  | .pid id => .pid (pid id)

@[expose] public def unterm : Lynx.Term → Option ConcurrentMachine.Value
  | .atom name => some (.atom name)
  | .integer n => some (.integer n)
  | .pid [] => some (.pid 0)
  | .pid [n + 1] => some (.pid (n + 1))
  | _ => none

@[simp] public theorem unterm_term (v : ConcurrentMachine.Value) : unterm (term v) = some v := by
  cases v with
  | atom _ => rfl
  | integer _ => rfl
  | pid id => cases id <;> rfl

/-- Reference selector transported into the runtime term representation. -/
@[expose] public def selector (predicate : ConcurrentMachine.Value → Bool) (message : Lynx.Term) : Option ConcurrentMachine.Value :=
  match unterm message with
  | some value => if predicate value then some value else none
  | none => none

/-- Both implementations select the oldest match and retain the same earlier
unmatched messages. This connects the concrete oracle to the actual runtime's
`selectMessage`, not just to another reference selector. -/
public theorem selectMessage_term (predicate : ConcurrentMachine.Value → Bool) (mailbox : List ConcurrentMachine.Value) :
    selectMessage (selector predicate) (mailbox.map term) =
      (ConcurrentMachine.select predicate mailbox).map (fun (value, rest) => (term value, value, rest.map term)) := by
  induction mailbox with
  | nil => rfl
  | cons value rest ih =>
    simp only [List.map_cons, selectMessage, ConcurrentMachine.select, selector, unterm_term]
    cases selected : predicate value with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih, Option.map_map]
      cases ConcurrentMachine.select predicate rest with
      | none => rfl
      | some pair => cases pair; rfl

/-- The corresponding Lynx process record, restricted to messages from the
root and a mailbox of representable terms. -/
@[expose] public def record (queue mailbox : List ConcurrentMachine.Value) : ProcessState :=
  { queue := queue.map fun value => ⟨[], .message (term value)⟩
    mailbox := mailbox.map term }

/-- The single-live-root state; all unrelated scheduler fields are empty. -/
@[expose] public def state (queue mailbox : List ConcurrentMachine.Value) : State :=
  { processes := [([], record queue mailbox)] }

/-- A fresh default Lynx runtime is the empty related root state. -/
public theorem initial_state : State.initial {} = state [] [] := rfl

/-- A first self-send enters the single-root running configuration through the
actual start transition. -/
public theorem start_self_send (message : ConcurrentMachine.Value) (next : Lynx.Result Lynx.Term) :
    Step (.start {} (.send [] (term message) next) (fun _ _ => 0)) (.internal [])
      (.running (state [] []) [([], Task.root (.send [] (term message) next))] none false) := by
  simp [Step, Config.successors, isRequest, initial_state]

/-- A root self-send appends exactly one message to its signal queue. -/
public theorem self_send_state (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) :
    (state queue mailbox).send [] [] (.message (term message)) = state (queue ++ [message]) mailbox := by
  simp [State.send, State.enqueue, State.process, State.record, State.set,
    insertRecord, Kernel.insertSorted_eq, insertSorted, state, record]

/-- Normalization retains a live root and its queued ordinary messages. -/
public theorem normalize_state (queue mailbox : List ConcurrentMachine.Value) :
    (state queue mailbox).normalize = state queue mailbox := by
  simp [State.normalize, State.keepsRecord, State.keepEntry, State.inertEntry,
    state, record]

/-- The single reference process and configuration used in this fragment. -/
@[expose] public def process (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value) :
    ConcurrentMachine.Process :=
  ⟨0, env, code, queue.map (fun value => (0, value)), mailbox, .running⟩

@[expose] public def machine (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value) :
    ConcurrentMachine.Config := ⟨1, [process env code queue mailbox]⟩

/-- Explicitly relate the reference process's PID, FIFO signal queue and
mailbox to a live Lynx record. Local code and environments are intentionally
not related by this predicate. -/
@[expose] public def Related (process : ConcurrentMachine.Process) (runtime : State) : Prop :=
  process.pid = 0 ∧ process.status = .running ∧
    ∃ queue mailbox : List ConcurrentMachine.Value,
      process.queue = queue.map (fun value => (0, value)) ∧
      process.mailbox = mailbox ∧ runtime = state queue mailbox

/-- The constructed process and runtime state satisfy the explicit relation. -/
public theorem related_process (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value) :
    Related (process env code queue mailbox) (state queue mailbox) := by
  exact ⟨rfl, rfl, queue, mailbox, rfl, rfl, rfl⟩

/-- The concrete reference oracle's corresponding self-send. -/
public theorem self_send_reference (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (message : ConcurrentMachine.Value) :
    ConcurrentMachine.own
      (machine env (.send name (.literal (.pid 0)) (.literal message) :: rest) queue mailbox)
      (process env (.send name (.literal (.pid 0)) (.literal message) :: rest) queue mailbox) =
    [.step (.send 0 0 message) (machine ((name, message) :: env) rest (queue ++ [message]) mailbox)] := by
  simp [ConcurrentMachine.own, ConcurrentMachine.value, ConcurrentMachine.update,
    ConcurrentMachine.enqueue, ConcurrentMachine.replace, machine, process]

/-- Any listed root task transition is an actual global configuration step. -/
public theorem root_task_step (runtime : State) (task : Lynx.Concurrent.Task Lynx.Term)
    (transition : Transition Lynx.Term)
    (enabled : transition ∈ task.transitions runtime []) :
    Step (.running runtime [([], task)] none false) transition.event
      (transition.apply [] [] none false) := by
  simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq,
    Kernel.map_eq, splits, List.flatMap_cons, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨transition, enabled, rfl⟩))))

/-- The two actual task transitions corresponding to a self-send. The sender's
continuation is supplied explicitly; code compilation is a separate issue. -/
public theorem self_send_task (queue mailbox : List ConcurrentMachine.Value) (message : ConcurrentMachine.Value)
    (next : Lynx.Result Lynx.Term) :
    (Task.root (.send [] (term message) next)).own (state queue mailbox) [] =
      [{ event := .send [] [] (term message),
         state := (state queue mailbox).send [] [] (.message (term message)),
         tasks := [([], Task.root next)] }] := by
  rfl
/-- A reference self-send is represented by a labelled step of the actual
Lynx configuration, with the message appended to the root's signal queue. -/
public theorem self_send_step (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) (next : Lynx.Result Lynx.Term) :
    Step (.running (state queue mailbox) [([], Task.root (.send [] (term message) next))] none false)
      (.send [] [] (term message))
      (.running (state (queue ++ [message]) mailbox).normalize [([], Task.root next)] none false) := by
  let transition : Transition Lynx.Term :=
    { event := .send [] [] (term message),
      state := (state queue mailbox).send [] [] (.message (term message)),
      tasks := [([], Task.root next)] }
  have enabled : transition ∈ (Task.root (.send [] (term message) next)).transitions (state queue mailbox) [] := by
    simp [Task.transitions, self_send_task, transition]
  have step := root_task_step (state queue mailbox) (Task.root (.send [] (term message) next)) transition enabled
  simpa [transition, Transition.apply, self_send_state] using step
/-- Handling the root's oldest queued message moves it to the mailbox. -/
public theorem handle_task (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) (computation : Lynx.Result Lynx.Term) :
    (Task.root computation).handle (state (message :: queue) mailbox) [] =
      [{ event := .handle [] ⟨[], .message (term message)⟩,
         state := state queue (mailbox ++ [message]),
         tasks := [([], Task.root computation)] }] := by
  simp [Task.handle, State.handle, State.append, State.modify, State.process,
    State.record, State.set, insertRecord, Kernel.insertSorted_eq, insertSorted, state, record]

/-- The same FIFO handling is a step in the actual configuration LTS. -/
public theorem handle_step (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) (computation : Lynx.Result Lynx.Term) :
    Step (.running (state (message :: queue) mailbox) [([], Task.root computation)] none false)
      (.handle [] ⟨[], .message (term message)⟩)
      (.running (state queue (mailbox ++ [message])) [([], Task.root computation)] none false) := by
  let transition : Transition Lynx.Term :=
    { event := .handle [] ⟨[], .message (term message)⟩,
      state := state queue (mailbox ++ [message]),
      tasks := [([], Task.root computation)] }
  have enabled : transition ∈ (Task.root computation).transitions (state (message :: queue) mailbox) [] := by
    simp only [Task.transitions, Kernel.append_eq, List.mem_append]
    exact Or.inl (Or.inr (by simp [handle_task, transition]))
  have step := root_task_step (state (message :: queue) mailbox) (Task.root computation) transition enabled
  simpa [transition, Transition.apply, normalize_state] using step

/-- The reference machine makes the corresponding queue-to-mailbox move. -/
public theorem handle_reference (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) :
    ConcurrentMachine.handle (machine env code (message :: queue) mailbox)
      (process env code (message :: queue) mailbox) =
    [.step (.handle 0 0 message) (machine env code queue (mailbox ++ [message]))] := by
  simp [ConcurrentMachine.handle, ConcurrentMachine.update, ConcurrentMachine.replace, machine, process]
/-- Replacing the root's mailbox with representable terms preserves its queue. -/
public theorem modify_mailbox (queue mailbox remaining : List ConcurrentMachine.Value) :
    (state queue mailbox).modify [] (fun record => {record with mailbox := remaining.map term}) =
      state queue remaining := by
  simp [State.modify, State.record, State.set, insertRecord, Kernel.insertSorted_eq,
    insertSorted, state, record]

/-- The actual runtime takes precisely the receive task transition predicted by
`selectMessage_term`. -/
public theorem receive_task (predicate : ConcurrentMachine.Value → Bool)
    (queue mailbox : List ConcurrentMachine.Value) (selected : ConcurrentMachine.Value)
    (remaining : List ConcurrentMachine.Value)
    (found : ConcurrentMachine.select predicate mailbox = some (selected, remaining))
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    (Task.root (.receive .infinity (fun _ => selector predicate) next)).own (state queue mailbox) [] =
      [{ event := .receive [] (term selected), state := state queue remaining,
         tasks := [([], Task.root (next (some selected)))] }] := by
  simp [Task.own, Task.root, State.process, State.record, state, record,
    selectMessage_term, found, State.modify, State.set, insertRecord, Kernel.insertSorted_eq,
    insertSorted]
/-- A successful selective receive is a step in the global runtime LTS. -/
public theorem receive_step (predicate : ConcurrentMachine.Value → Bool)
    (queue mailbox : List ConcurrentMachine.Value) (selected : ConcurrentMachine.Value)
    (remaining : List ConcurrentMachine.Value)
    (found : ConcurrentMachine.select predicate mailbox = some (selected, remaining))
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    Step (.running (state queue mailbox)
      [([], Task.root (.receive .infinity (fun _ => selector predicate) next))] none false)
      (.receive [] (term selected))
      (.running (state queue remaining) [([], Task.root (next (some selected)))] none false) := by
  let transition : Transition Lynx.Term :=
    { event := .receive [] (term selected), state := state queue remaining,
      tasks := [([], Task.root (next (some selected)))] }
  have enabled : transition ∈
      (Task.root (.receive .infinity (fun _ => selector predicate) next)).transitions (state queue mailbox) [] := by
    simp [Task.transitions, receive_task predicate queue mailbox selected remaining found next, transition]
  have step := root_task_step (state queue mailbox)
    (Task.root (.receive .infinity (fun _ => selector predicate) next)) transition enabled
  simpa [transition, Transition.apply, normalize_state] using step

/-- The concrete reference machine takes the same exact-value receive. -/
public theorem receive_reference (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (expected selected : ConcurrentMachine.Value)
    (remaining : List ConcurrentMachine.Value)
    (found : ConcurrentMachine.select (fun value => value == expected) mailbox = some (selected, remaining)) :
    ConcurrentMachine.own
      (machine env (.receive name (.equals (.literal expected)) :: rest) queue mailbox)
      (process env (.receive name (.equals (.literal expected)) :: rest) queue mailbox) =
    [.step (.receive 0 selected) (machine ((name, selected) :: env) rest queue remaining)] := by
  simp [ConcurrentMachine.own, ConcurrentMachine.value, ConcurrentMachine.update,
    ConcurrentMachine.replace, machine, process, found]
/-- One concrete-oracle self-send and the actual runtime self-send reach
related signal queues and mailboxes. The continuation relation is not claimed. -/
public theorem self_send_preserved (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (message : ConcurrentMachine.Value)
    (next : Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.send name (.literal (.pid 0)) (.literal message) :: rest
    let after := process ((name, message) :: env) rest (queue ++ [message]) mailbox
    ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox) =
        [.step (.send 0 0 message) (machine ((name, message) :: env) rest (queue ++ [message]) mailbox)] ∧
      Related after (state (queue ++ [message]) mailbox) ∧
      Step (.running (state queue mailbox) [([], Task.root (.send [] (term message) next))] none false)
        (.send [] [] (term message))
        (.running (state (queue ++ [message]) mailbox) [([], Task.root next)] none false) := by
  refine ⟨self_send_reference env name rest queue mailbox message,
    related_process ((name, message) :: env) rest (queue ++ [message]) mailbox, ?_⟩
  simpa only [normalize_state] using self_send_step queue mailbox message next

/-- A concrete-oracle signal handling step and the runtime handling step move
the same oldest queued value to the end of the mailbox. -/
public theorem handle_preserved (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) (computation : Lynx.Result Lynx.Term) :
    ConcurrentMachine.handle (machine env code (message :: queue) mailbox)
        (process env code (message :: queue) mailbox) =
      [.step (.handle 0 0 message) (machine env code queue (mailbox ++ [message]))] ∧
    Related (process env code queue (mailbox ++ [message])) (state queue (mailbox ++ [message])) ∧
    Step (.running (state (message :: queue) mailbox) [([], Task.root computation)] none false)
      (.handle [] ⟨[], .message (term message)⟩)
      (.running (state queue (mailbox ++ [message])) [([], Task.root computation)] none false) :=
  ⟨handle_reference env code queue mailbox message,
    related_process env code queue (mailbox ++ [message]), handle_step queue mailbox message computation⟩

/-- An exact-value selective receive removes the same oldest matching message
and leaves related mailboxes. The post-receive computation is a parameter. -/
public theorem receive_preserved (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (expected selected : ConcurrentMachine.Value)
    (remaining : List ConcurrentMachine.Value)
    (found : ConcurrentMachine.select (fun value => value == expected) mailbox = some (selected, remaining))
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.receive name (.equals (.literal expected)) :: rest
    ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox) =
        [.step (.receive 0 selected) (machine ((name, selected) :: env) rest queue remaining)] ∧
      Related (process ((name, selected) :: env) rest queue remaining) (state queue remaining) ∧
      Step (.running (state queue mailbox)
        [([], Task.root (.receive .infinity (fun _ => selector (fun value => value == expected)) next))] none false)
        (.receive [] (term selected))
        (.running (state queue remaining) [([], Task.root (next (some selected)))] none false) :=
  ⟨receive_reference env name rest queue mailbox expected selected remaining found,
    related_process ((name, selected) :: env) rest queue remaining,
    receive_step (fun value => value == expected) queue mailbox selected remaining found next⟩
/-- Reading `self()` is an internal runtime step that preserves the process
record; the reference machine binds its root PID in the local environment. -/
public theorem self_preserved (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (next : Lynx.PID → Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.self name :: rest
    ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox) =
        [.step (.self 0) (machine ((name, .pid 0) :: env) rest queue mailbox)] ∧
      Related (process ((name, .pid 0) :: env) rest queue mailbox) (state queue mailbox) ∧
      Step (.running (state queue mailbox) [([], Task.root (.get (fun env => next env.currentPid)))] none false)
        (.internal [])
        (.running (state queue mailbox) [([], Task.root (next []))] none false) := by
  refine ⟨?_, related_process ((name, .pid 0) :: env) rest queue mailbox, ?_⟩
  · simp [ConcurrentMachine.own, ConcurrentMachine.update, ConcurrentMachine.replace, machine, process]
  · let transition : Transition Lynx.Term :=
      { event := .internal [], state := state queue mailbox, tasks := [([], Task.root (next []))] }
    have enabled : transition ∈
        (Task.root (.get (fun env => next env.currentPid))).transitions (state queue mailbox) [] := by
      simp [Task.transitions, Task.own, Task.root, State.view, transition]
    have step := root_task_step (state queue mailbox)
      (Task.root (.get (fun env => next env.currentPid))) transition enabled
    simpa [transition, Transition.apply, normalize_state] using step
/-- When no mailbox message matches, an infinite receive has no own step in
either machine. Pending signals may still be handled by a separate step. -/
public theorem receive_wait_preserved (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (expected : ConcurrentMachine.Value)
    (missing : ConcurrentMachine.select (fun value => value == expected) mailbox = none)
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.receive name (.equals (.literal expected)) :: rest
    ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox) = [] ∧
      (Task.root (.receive .infinity (fun _ => selector (fun value => value == expected)) next)).own
        (state queue mailbox) [] = [] := by
  constructor
  · simp [ConcurrentMachine.own, ConcurrentMachine.value, process, missing]
  · simp [Task.own, Task.root, State.process, State.record, state, record, selectMessage_term, missing]
/-- With no mailbox match, the root's immediate receive times out precisely
when no ordinary self-originated signal is queued. -/
public theorem receive_zero_own (queue mailbox : List ConcurrentMachine.Value)
    (expected : ConcurrentMachine.Value)
    (missing : ConcurrentMachine.select (fun value => value == expected) mailbox = none)
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    (Task.root (.receive .immediate (fun _ => selector (fun value => value == expected)) next)).own
      (state queue mailbox) [] =
      (if queue.isEmpty then
        [{ event := .timeout [], state := state queue mailbox, tasks := [([], Task.root (next none))] }]
       else []) := by
  cases queue <;>
    simp [Task.own, Task.root, State.process, State.record, state, record,
      selectMessage_term, missing, Kernel.any_eq, State.awaitedEntry, State.inertEntry, clock]

/-- The empty-queue timeout is a global step that preserves the unmatched
mailbox and passes `none` to the receive continuation. -/
public theorem receive_zero_step (mailbox : List ConcurrentMachine.Value)
    (expected : ConcurrentMachine.Value)
    (missing : ConcurrentMachine.select (fun value => value == expected) mailbox = none)
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    Step (.running (state [] mailbox)
        [([], Task.root (.receive .immediate (fun _ => selector (fun value => value == expected)) next))]
        none false)
      (.timeout []) (.running (state [] mailbox) [([], Task.root (next none))] none false) := by
  let task : Lynx.Concurrent.Task Lynx.Term :=
    Task.root (.receive .immediate (fun _ => selector (fun value => value == expected)) next)
  let transition : Transition Lynx.Term :=
    { event := .timeout [], state := state [] mailbox, tasks := [([], Task.root (next none))] }
  have enabled : transition ∈ task.transitions (state [] mailbox) [] := by
    simp [task, transition, Task.transitions, receive_zero_own [] mailbox expected missing next]
  have step := root_task_step (state [] mailbox) task transition enabled
  simpa [task, transition, Transition.apply, normalize_state] using step

/-- An own step of the single reference process is an enabled global choice. -/
public theorem reference_own_choice (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value)
    (branch : Lynx.Shen.ConcurrentReference.Branch ConcurrentMachine.Config ConcurrentMachine.Event String)
    (enabled : branch ∈ ConcurrentMachine.own (machine env code queue mailbox) (process env code queue mailbox)) :
    branch ∈ ConcurrentMachine.choices (machine env code queue mailbox) := by
  apply (ConcurrentMachine.choices_iff_enabled _ _).mpr
  exact .own _ _ (by simp [machine]) enabled

/-- A signal handling step of the single reference process is an enabled
global choice, independently of whether its own step is enabled. -/
public theorem reference_handle_choice (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value)
    (branch : Lynx.Shen.ConcurrentReference.Branch ConcurrentMachine.Config ConcurrentMachine.Event String)
    (enabled : branch ∈ ConcurrentMachine.handle (machine env code queue mailbox) (process env code queue mailbox)) :
    branch ∈ ConcurrentMachine.choices (machine env code queue mailbox) := by
  apply (ConcurrentMachine.choices_iff_enabled _ _).mpr
  exact .handle _ _ (by simp [machine]) enabled

/-- Reading the root PID is enabled globally in both transition systems. -/
public theorem self_global (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (next : Lynx.PID → Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.self name :: rest
    Lynx.Shen.ConcurrentReference.Branch.step (.self 0) (machine ((name, .pid 0) :: env) rest queue mailbox) ∈
      ConcurrentMachine.choices (machine env code queue mailbox) ∧
    Related (process ((name, .pid 0) :: env) rest queue mailbox) (state queue mailbox) ∧
    Step (.running (state queue mailbox) [([], Task.root (.get (fun env => next env.currentPid)))] none false)
      (.internal []) (.running (state queue mailbox) [([], Task.root (next []))] none false) := by
  have corresponding := self_preserved env name rest queue mailbox next
  refine ⟨reference_own_choice _ _ _ _ _ ?_, corresponding.2⟩
  rw [corresponding.1]
  exact List.mem_cons_self ..

/-- Both complete transition enumerators contain the corresponding self-send
choices, and their post-step process records are related. -/
public theorem self_send_global (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (message : ConcurrentMachine.Value)
    (next : Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.send name (.literal (.pid 0)) (.literal message) :: rest
    Lynx.Shen.ConcurrentReference.Branch.step (.send 0 0 message)
        (machine ((name, message) :: env) rest (queue ++ [message]) mailbox) ∈
      ConcurrentMachine.choices (machine env code queue mailbox) ∧
    Related (process ((name, message) :: env) rest (queue ++ [message]) mailbox)
      (state (queue ++ [message]) mailbox) ∧
    Step (.running (state queue mailbox) [([], Task.root (.send [] (term message) next))] none false)
      (.send [] [] (term message))
      (.running (state (queue ++ [message]) mailbox) [([], Task.root next)] none false) := by
  have corresponding := self_send_preserved env name rest queue mailbox message next
  refine ⟨reference_own_choice _ _ _ _ _ ?_, corresponding.2⟩
  rw [corresponding.1]
  exact List.mem_cons_self ..

/-- Both complete transition enumerators contain the corresponding FIFO
signal-handling choices. -/
public theorem handle_global (env : List (String × ConcurrentMachine.Value))
    (code : List ConcurrentMachine.Instruction) (queue mailbox : List ConcurrentMachine.Value)
    (message : ConcurrentMachine.Value) (computation : Lynx.Result Lynx.Term) :
    Lynx.Shen.ConcurrentReference.Branch.step (.handle 0 0 message)
        (machine env code queue (mailbox ++ [message])) ∈
      ConcurrentMachine.choices (machine env code (message :: queue) mailbox) ∧
    Related (process env code queue (mailbox ++ [message])) (state queue (mailbox ++ [message])) ∧
    Step (.running (state (message :: queue) mailbox) [([], Task.root computation)] none false)
      (.handle [] ⟨[], .message (term message)⟩)
      (.running (state queue (mailbox ++ [message])) [([], Task.root computation)] none false) := by
  have corresponding := handle_preserved env code queue mailbox message computation
  refine ⟨reference_handle_choice _ _ _ _ _ ?_, corresponding.2⟩
  rw [corresponding.1]
  exact List.mem_cons_self ..

/-- Both complete transition enumerators contain the corresponding successful
exact-value receive choices. -/
public theorem receive_global (env : List (String × ConcurrentMachine.Value))
    (name : String) (rest : List ConcurrentMachine.Instruction)
    (queue mailbox : List ConcurrentMachine.Value) (expected selected : ConcurrentMachine.Value)
    (remaining : List ConcurrentMachine.Value)
    (found : ConcurrentMachine.select (fun value => value == expected) mailbox = some (selected, remaining))
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    let code := ConcurrentMachine.Instruction.receive name (.equals (.literal expected)) :: rest
    Lynx.Shen.ConcurrentReference.Branch.step (.receive 0 selected)
        (machine ((name, selected) :: env) rest queue remaining) ∈
      ConcurrentMachine.choices (machine env code queue mailbox) ∧
    Related (process ((name, selected) :: env) rest queue remaining) (state queue remaining) ∧
    Step (.running (state queue mailbox)
      [([], Task.root (.receive .infinity (fun _ => selector (fun value => value == expected)) next))] none false)
      (.receive [] (term selected))
      (.running (state queue remaining) [([], Task.root (next (some selected)))] none false) := by
  have corresponding := receive_preserved env name rest queue mailbox expected selected remaining found next
  refine ⟨reference_own_choice _ _ _ _ _ ?_, corresponding.2⟩
  rw [corresponding.1]
  exact List.mem_cons_self ..
/-- A complete four-step prefix of the actual runtime for self-send followed by
an infinite receive. The final continuation is still an explicit parameter. -/
public theorem self_send_receive_run (message : ConcurrentMachine.Value)
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    let receiving : Lynx.Result Lynx.Term :=
      .receive .infinity (fun _ => selector (fun value => value == message)) next
    Run (.start {} (.send [] (term message) receiving) (fun _ _ => 0))
      [.internal [], .send [] [] (term message), .handle [] ⟨[], .message (term message)⟩,
       .receive [] (term message)]
      (.running (state [] []) [([], Task.root (next (some message)))] none false) := by
  let receiving : Lynx.Result Lynx.Term :=
    .receive .infinity (fun _ => selector (fun value => value == message)) next
  apply Run.step (start_self_send message receiving)
  have sending : Step
      (.running (state [] []) [([], Task.root (.send [] (term message) receiving))] none false)
      (.send [] [] (term message))
      (.running (state [message] []) [([], Task.root receiving)] none false) := by
    simpa only [normalize_state, List.nil_append] using self_send_step [] [] message receiving
  apply Run.step sending
  apply Run.step (handle_step [] [] message receiving)
  have chosen : ConcurrentMachine.select (fun value => value == message) [message] = some (message, []) := by
    simp [ConcurrentMachine.select, ConcurrentMachine.value_beq_self]
  apply Run.step (receive_step (fun value => value == message) [] [message] message [] chosen next)
  exact .refl
/-- A finite prefix of enabled concrete-reference choices. -/
public inductive ReferenceRun : ConcurrentMachine.Config → List ConcurrentMachine.Event →
    ConcurrentMachine.Config → Prop where
  | refl : ReferenceRun config [] config
  | step : Lynx.Shen.ConcurrentReference.Branch.step event next ∈ ConcurrentMachine.choices first →
      ReferenceRun next events last → ReferenceRun first (event :: events) last

/-- The reference and actual runtime both admit a self-send/handle/receive
prefix, and their final process records are related. This is a fixed fragment,
not a simulation of arbitrary code or a theorem about all schedules. -/
public theorem self_send_receive_correspondence
    (env : List (String × ConcurrentMachine.Value)) (sent received : String)
    (rest : List ConcurrentMachine.Instruction) (message : ConcurrentMachine.Value)
    (next : Option ConcurrentMachine.Value → Lynx.Result Lynx.Term) :
    let receiveCode := ConcurrentMachine.Instruction.receive received (.equals (.literal message)) :: rest
    let initial := machine env (.send sent (.literal (.pid 0)) (.literal message) :: receiveCode) [] []
    let sentEnv := (sent, message) :: env
    let finalEnv := (received, message) :: sentEnv
    let receiving : Lynx.Result Lynx.Term := .receive .infinity (fun _ => selector (fun value => value == message)) next
    ReferenceRun initial [.send 0 0 message, .handle 0 0 message, .receive 0 message]
        (machine finalEnv rest [] []) ∧
      Run (.start {} (.send [] (term message) receiving) (fun _ _ => 0))
        [.internal [], .send [] [] (term message), .handle [] ⟨[], .message (term message)⟩,
         .receive [] (term message)]
        (.running (state [] []) [([], Task.root (next (some message)))] none false) ∧
      Related (process finalEnv rest [] []) (state [] []) := by
  let receiveCode := ConcurrentMachine.Instruction.receive received (.equals (.literal message)) :: rest
  let sentEnv := (sent, message) :: env
  have chosen : ConcurrentMachine.select (fun value => value == message) [message] = some (message, []) := by
    simp [ConcurrentMachine.select, ConcurrentMachine.value_beq_self]
  refine ⟨?_, self_send_receive_run message next, related_process ((received, message) :: sentEnv) rest [] []⟩
  apply ReferenceRun.step (self_send_global env sent receiveCode [] [] message (.ok (.atom "unused"))).1
  apply ReferenceRun.step (handle_global sentEnv receiveCode [] [] message (.ok (.atom "unused"))).1
  apply ReferenceRun.step (receive_global sentEnv received rest [] [message] message message [] chosen next).1
  exact .refl

/-- A nontrapping process that requests OTP-style `exit/2` on itself waits
for its own queued exit signal. That signal terminates it even for `normal`,
and converts `kill` to `killed`. These are the request and handling obligations
for the exploratory Shen self-exit instruction. -/
public theorem self_exit_request_and_handle (state : State) (id : Lynx.PID) (reason : Lynx.Term)
    (next : Lynx.Term → Lynx.Result Lynx.Term) (nontrapping : (state.process id).trapExit = false) :
    state.request id next (.exit id reason true) =
        .wait .exit (state.send id id (.exit reason false true)) ∧
      state.handle id (some .exit) ⟨id, .exit reason false true⟩ =
        (state, none, some (if isKill reason then .atom "killed" else reason)) := by
  constructor
  · simp [State.request, nontrapping]
  · simp [State.handle, State.exitSignal, nontrapping]

/-- The asynchronous self-signal flag never enters the synchronous wait, even
for `kill` or a nontrapping sender. Its signal is consequently not marked as
the synchronous self-exit special case. -/
public theorem self_signal_request (state : State) (id : Lynx.PID) (reason : Lynx.Term)
    (next : Lynx.Term → Lynx.Result Lynx.Term) :
    state.request id next (.exit id reason false) =
      .reply (.atom "true") (state.send id id (.exit reason false false)) := by
  simp [State.request]

/-- The task step exposes the distinction to the scheduler: `exit/2` waits
for delivery, whereas `exit_signal/2` can execute its continuation. -/
public theorem self_exit_task_flag (state : State) (id : Lynx.PID) (reason : Lynx.Term)
    (next : Lynx.Term → Lynx.Result Lynx.Term)
    (finish : Except Lynx.Exception Lynx.Term → Option (Except Lynx.Exception Lynx.Term))
    (nontrapping : (state.process id).trapExit = false) :
    let synchronous := Lynx.Result.request (.exit id reason true) next
    let asynchronous := Lynx.Result.request (.exit id reason false) next
    (Task.mk synchronous finish none).own state id =
      [{ event := .request id (.exit id reason true) none
         state := state.send id id (.exit reason false true)
         tasks := [(id, ⟨synchronous, finish, some (.exit, next)⟩)] }] ∧
    (Task.mk asynchronous finish none).own state id =
      [{ event := .request id (.exit id reason false) (some (.atom "true"))
         state := state.send id id (.exit reason false false)
         tasks := [(id, ⟨next (.atom "true"), finish, none⟩)] }] := by
  simp [Task.own, State.request, nontrapping]

/-- The exit signal is appended after the ordinary messages already queued
for the single live root. -/
public theorem self_exit_queued (queue mailbox : List ConcurrentMachine.Value) (reason : Lynx.Term) :
    ((state queue mailbox).send [] [] (.exit reason false true)).process [] =
      { record queue mailbox with
        queue := (record queue mailbox).queue ++ [⟨[], .exit reason false true⟩] } := by
  simp [State.send, State.enqueue, State.process, State.record, State.set,
    insertRecord, Kernel.insertSorted_eq, insertSorted, Kernel.append_eq, state, record]

/-- On a concrete live record, synchronous self-exit appends after any earlier
signals, rather than replacing or jumping ahead of the existing queue. -/
public theorem self_exit_queued_after (queue : List Entry) (reason : Lynx.Term) :
    let id : Lynx.PID := []
    let record : ProcessState := { queue := queue }
    let state : State := { processes := [(id, record)] }
    ((state.send id id (.exit reason false true)).process id).queue =
      queue ++ [⟨id, .exit reason false true⟩] := by
  simp [State.send, State.enqueue, State.process, State.record, State.set,
    insertRecord, Kernel.insertSorted_eq, insertSorted, Kernel.append_eq]

/-- While a synchronous self-exit waits, neither the continuation nor a choice
can run. Once its signal reaches the head, a nontrapping process ends rather
than resuming that continuation. Earlier queued signals may still be handled. -/
public theorem self_exit_waiting_fatal (state : State) (id : Lynx.PID)
    (reason : Lynx.Term) (rest : List Entry)
    (computation : Lynx.Result Lynx.Term)
    (finish : Except Lynx.Exception Lynx.Term → Option (Except Lynx.Exception Lynx.Term))
    (next : Lynx.Term → Lynx.Result Lynx.Term)
    (queued : (state.process id).queue = ⟨id, .exit reason false true⟩ :: rest)
    (nontrapping : ((state.set id { state.process id with queue := rest }).process id).trapExit = false) :
    let task : Lynx.Concurrent.Task Lynx.Term := ⟨computation, finish, some (.exit, next)⟩
    let popped := state.set id { state.process id with queue := rest }
    let exitReason := if isKill reason then .atom "killed" else reason
    task.own state id = [] ∧ task.choices state id = [] ∧
      task.handle state id =
        [Task.ended finish (.handle id ⟨id, .exit reason false true⟩)
          popped id exitReason (.error (.exit exitReason))] := by
  simp [Task.own, Task.choices, Task.handle, queued, State.handle, State.exitSignal, nontrapping]

/-- An older message can be handled while the exit is pending, but it does not
resume the blocked continuation. This rules out skipping the signal queue when
reasoning about synchronous self-exit. -/
public theorem self_exit_waiting_older_message (state : State) (id source : Lynx.PID)
    (message : Lynx.Term) (rest : List Entry)
    (computation : Lynx.Result Lynx.Term)
    (finish : Except Lynx.Exception Lynx.Term → Option (Except Lynx.Exception Lynx.Term))
    (next : Lynx.Term → Lynx.Result Lynx.Term)
    (queued : (state.process id).queue = ⟨source, .message message⟩ :: rest) :
    let task : Lynx.Concurrent.Task Lynx.Term := ⟨computation, finish, some (.exit, next)⟩
    task.handle state id =
      [{ event := .handle id ⟨source, .message message⟩
         state := (state.set id { state.process id with queue := rest }).append id message
         tasks := [(id, task)] }] := by
  simp [Task.handle, queued, State.handle]

private theorem send_to_inactive_of_fallback (state : State) (source target : Lynx.PID)
    (signal : Signal) (unparked : (state.process source).parked = none)
    (inactive : state.alive target = false) (fallback : state.fallback source target signal = state) :
    state.send source target signal = state := by
  unfold State.alive at inactive
  cases recorded : state.record target with
  | none => simp [State.send, State.enqueue, unparked, recorded, fallback]
  | some process =>
    simp only [recorded] at inactive
    simp [State.send, State.enqueue, unparked, recorded, inactive, fallback]

/-- Sending an ordinary message to a missing or exiting target leaves the
state alone when the sender has no parked monitor. -/
public theorem send_to_inactive (state : State) (source target : Lynx.PID)
    (message : Lynx.Term) (unparked : (state.process source).parked = none)
    (inactive : state.alive target = false) :
    state.send source target (.message message) = state :=
  send_to_inactive_of_fallback state source target (.message message) unparked inactive rfl

/-- A child that delivers a DOWN to an already inactive watcher leaves the
state alone when it has no parked monitor. -/
public theorem down_to_inactive (state : State) (child watcher : Lynx.PID)
    (reference : List Nat) (reason : Lynx.Term) (unparked : (state.process child).parked = none)
    (inactive : state.alive watcher = false) :
    state.send child watcher (.down reference reason) = state :=
  send_to_inactive_of_fallback state child watcher (.down reference reason) unparked inactive rfl

/-- Dropping a send to an inactive target still advances the source task to
its normal continuation. -/
public theorem send_to_inactive_own (state : State) (source target : Lynx.PID)
    (message : Lynx.Term) (next : Lynx.Result Lynx.Term)
    (unparked : (state.process source).parked = none) (inactive : state.alive target = false) :
    (Task.root (.send target message next)).own state source =
      [{ event := .send source target message, state, tasks := [(source, Task.root next)] }] := by
  simp [Task.own, Task.root, send_to_inactive state source target message unparked inactive]

/-- A non-self exit request replies immediately. An ordinary signal handled
by a nontrapping target ignores `normal` and translates `kill` to `killed`. -/
public theorem remote_exit_request_and_handle (state : State) (source target : Lynx.PID)
    (reason : Lynx.Term) (next : Lynx.Term → Lynx.Result Lynx.Term)
    (different : target ≠ source) (nontrapping : (state.process target).trapExit = false) :
    state.request source next (.exit target reason true) =
        .reply (.atom "true") (state.send source target (.exit reason false false)) ∧
      state.handle target none ⟨source, .exit reason false false⟩ =
        (state, none, if isNormal reason then none
          else some (if isKill reason then .atom "killed" else reason)) := by
  constructor
  · simp [State.request, different]
  · cases normal : isNormal reason <;> simp [State.handle, State.exitSignal, nontrapping, normal]

/-- Delivery to a live target appends behind its pending signals when the
sender has no parked monitor; delivery to an inactive target is discarded.
The sender's request returns `true` in both cases. -/
public theorem remote_exit_delivery (state : State) (source target : Lynx.PID)
    (reason : Lynx.Term) (next : Lynx.Term → Lynx.Result Lynx.Term)
    (different : target ≠ source) (unparked : (state.process source).parked = none) :
    state.request source next (.exit target reason true) =
      .reply (.atom "true") (match state.record target with
        | some process =>
          if process.exiting.isNone then
            state.set target { process with
              queue := process.queue ++ [⟨source, .exit reason false false⟩] }
          else state
        | none => state) := by
  cases recorded : state.record target <;>
    simp [State.request, different, State.send, unparked, State.enqueue, State.fallback,
      Kernel.append_eq, recorded]

/-- Handling the oldest ordinary non-self exit signal stops the receiving
task for a non-`normal` reason when its process does not trap exits. -/
public theorem remote_exit_fatal_task (state : State) (source target : Lynx.PID)
    (task : Lynx.Concurrent.Task Lynx.Term) (reason : Lynx.Term) (rest : List Entry)
    (queued : (state.process target).queue = ⟨source, .exit reason false false⟩ :: rest)
    (nontrapping : ((state.set target { state.process target with queue := rest }).process target).trapExit = false)
    (fatal : isNormal reason = false) :
    let popped := state.set target { state.process target with queue := rest }
    let exitReason := if isKill reason then .atom "killed" else reason
    task.handle state target =
      [Task.ended task.finish (.handle target ⟨source, .exit reason false false⟩)
        popped target exitReason (.error (.exit exitReason))] := by
  simp [Task.handle, queued, State.handle, State.exitSignal, nontrapping, fatal]

/-- An ordinary non-self `normal` exit at the head of the queue is consumed
without modifying the mailbox, current computation, or wait state. -/
public theorem remote_normal_exit_task (state : State) (source target : Lynx.PID)
    (task : Lynx.Concurrent.Task Lynx.Term) (rest : List Entry)
    (queued : (state.process target).queue = ⟨source, .exit (.atom "normal") false false⟩ :: rest)
    (nontrapping : ((state.set target { state.process target with queue := rest }).process target).trapExit = false) :
    task.handle state target =
      [{ event := .handle target ⟨source, .exit (.atom "normal") false false⟩,
         state := state.set target { state.process target with queue := rest },
         tasks := [(target, task)] }] := by
  simp [Task.handle, queued, State.handle, State.exitSignal, nontrapping, isNormal]

/-- Monitored spawn registers both ends before the first child can step.
The single-root starting state allocates its first child and first reference. -/
public theorem root_spawn_monitor (queue mailbox : List ConcurrentMachine.Value) :
    let (child, spawned) := (state queue mailbox).spawnWith [] { monitor := true }
    child = [1] ∧
      (spawned.process []).monitoring = [([1], child)] ∧
      (spawned.process child).monitors = [([1], [])] ∧
      (spawned.process []).refCounter = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Termination schedules a separate DOWN phase. An earlier message from the
same monitored child remains ahead of the DOWN signal in the parent's queue. -/
public theorem monitored_child_down_fifo (message reason : Lynx.Term) :
    let (child, spawned) := (state [] []).spawnWith [] { monitor := true }
    let ended := (spawned.send child [] (.message message)).terminate child reason
    (ended.process []).queue = [⟨child, .message message⟩] ∧
      (ended.phase child).map (fun notified => (notified.process []).queue) =
        some [⟨child, .message message⟩, ⟨child, .down [1] reason⟩] := by
  exact ⟨rfl, rfl⟩

/-- Handling the first child's DOWN appends the OTP-shaped message and
removes the parent's monitor entry, making any duplicate DOWN inert. -/
public theorem monitored_child_down_handle (reason : Lynx.Term) :
    let (child, spawned) := (state [] []).spawnWith [] { monitor := true }
    let handled := (spawned.handle [] none ⟨child, .down [1] reason⟩).1
    (handled.process []).mailbox =
        [.tuple #[.atom "DOWN", .reference [1], .atom "process", .pid child, reason]] ∧
      (handled.process []).monitoring = [] ∧
      handled.inertEntry [] ⟨child, .down [1] reason⟩ = true := by
  cases normal : isNormal reason <;> simp only [State.handle, normal] <;> exact ⟨rfl, rfl, rfl⟩

/-- Two monitored spawns from the initial root allocate distinct references
and leave both registrations live. -/
public theorem root_two_monitored_children (queue mailbox : List ConcurrentMachine.Value) :
    let (first, afterFirst) := (state queue mailbox).spawnWith [] { monitor := true }
    let (second, afterSecond) := afterFirst.spawnWith [] { monitor := true }
    first = [1] ∧ second = [2] ∧
      (afterSecond.process []).monitoring = [([1], first), ([2], second)] ∧
      (afterSecond.process first).monitors = [([1], [])] ∧
      (afterSecond.process second).monitors = [([2], [])] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Lynx.Shen.ConcurrentRefinement
