module

public import Lynx.Shen.ConcurrentReference

/-! A concrete oracle for a restricted, closed fragment of the experimental
Shen message machine. This is not yet a proof about Shen or translated Core.
It supports atoms, integers and local PIDs, literal/variable expressions,
and the self, spawn, send, bounded integer builtins, infinite selective receive
and return instructions. -/

namespace Lynx.Shen.ConcurrentMachine

open Lynx.Shen.ConcurrentReference

public inductive Value where
  | atom (name : String)
  | integer (value : Int)
  | pid (id : Nat)
  deriving Repr, DecidableEq, BEq

/-- The concrete value equality used by selective receive is reflexive. -/
public theorem value_beq_self (v : Value) : (v == v) = true := by
  cases v with
  | atom name => change (name == name) = true; simp
  | integer value => change (value == value) = true; simp
  | pid id => change (id == id) = true; simp

/-- Comparing to an atom agrees with the atom payload equality. -/
public theorem value_beq_atom (value : Value) (name : String) :
    (value == .atom name) = match value with
      | .atom actual => actual == name
      | _ => false := by
  cases value <;> rfl

public inductive Expr where
  | literal (value : Value)
  | variable (name : String)
  deriving Repr, DecidableEq, BEq

public inductive Pattern where
  | any
  | equals (value : Expr)
  deriving Repr, DecidableEq, BEq

public inductive Instruction where
  | self (name : String)
  | spawn (name : String) (child : List Instruction)
  | builtin (name operator : String) (arguments : List Expr)
  | send (name : String) (destination message : Expr)
  | receive (name : String) (pattern : Pattern)
  | returnValue (value : Expr)
  deriving Repr, BEq

public inductive Status where
  | running
  | done (value : Value)
  deriving Repr, DecidableEq, BEq

public structure Process where
  pid : Nat
  env : List (String × Value)
  code : List Instruction
  queue : List (Nat × Value)
  mailbox : List Value
  status : Status
  deriving Repr, BEq

public structure Config where
  nextPid : Nat
  processes : List Process
  deriving Repr, BEq

public inductive Event where
  | self (pid : Nat)
  | spawn (pid child : Nat)
  | builtin (pid : Nat)
  | send (source target : Nat) (value : Value)
  | receive (pid : Nat) (value : Value)
  | handle (pid source : Nat) (value : Value)
  | exit (pid : Nat) (value : Value)
  deriving Repr, DecidableEq, BEq

@[expose] public def value (env : List (String × Value)) : Expr → Option Value
  | .literal v => some v
  | .variable name => (env.find? (fun entry => entry.1 == name)).map Prod.snd

@[expose] public def replace (id : Nat) (process : Process) : List Process → List Process
  | [] => []
  | p :: rest => if p.pid == id then process :: rest else p :: replace id process rest

@[expose] public def enqueue (config : Config) (source target : Nat) (message : Value) : Config :=
  match config.processes.find? (fun p => p.pid == target) with
  | some p => match p.status with
    | .running => {config with processes := replace target {p with queue := p.queue ++ [(source, message)]} config.processes}
    | .done _ => config
  | none => config

/-- Select the first matching handled message, preserving every skipped message. -/
@[expose] public def select (predicate : Value → Bool) : List Value → Option (Value × List Value)
  | [] => none
  | message :: rest =>
    if predicate message then some (message, rest)
    else (select predicate rest).map fun (found, remaining) => (found, message :: remaining)

@[simp] public theorem select_head (predicate : Value → Bool) (message : Value) (rest : List Value)
    (matched : predicate message = true) : select predicate (message :: rest) = some (message, rest) := by
  simp [select, matched]

@[simp] public theorem select_skip (predicate : Value → Bool) (message : Value) (rest : List Value)
    (misses : predicate message = false) :
    select predicate (message :: rest) =
      (select predicate rest).map (fun (found, remaining) => (found, message :: remaining)) := by
  simp [select, misses]

/-- A successful selective receive consumes exactly one handled message. -/
public theorem select_length (predicate : Value → Bool) (mailbox : List Value)
    (selected : Value) (remaining : List Value)
    (result : select predicate mailbox = some (selected, remaining)) :
    mailbox.length = remaining.length + 1 := by
  induction mailbox generalizing selected remaining with
  | nil => simp [select] at result
  | cons message rest ih =>
    by_cases matchHead : predicate message = true
    · simp [select, matchHead] at result
      obtain ⟨_, rfl⟩ := result
      simp
    · have miss : predicate message = false := Bool.eq_false_iff.mpr matchHead
      cases tail : select predicate rest with
      | none => simp [select, miss, tail] at result
      | some found =>
        rcases found with ⟨value, tailRemaining⟩
        have tailLength := ih value tailRemaining tail
        simp [select, miss, tail] at result
        obtain ⟨_, rfl⟩ := result
        simp [tailLength, Nat.add_comm]

@[expose] public def update (config : Config) (process : Process) : Config :=
  {config with processes := replace process.pid process config.processes}

/-- Evaluate the probe's argument list, blocking if any variable is unbound. -/
@[expose] public def values (env : List (String × Value)) : List Expr → Option (List Value)
  | [] => some []
  | expression :: rest => do
      let first ← value env expression
      let tail ← values env rest
      pure (first :: tail)

/-- Only the bounded arithmetic and equality fragment in the Shen probe is
modeled. Unsupported operators or arguments are not Erlang outcomes. -/
@[expose] public def builtin (operator : String) (arguments : Option (List Value)) : Except String Value :=
  match arguments with
  | none => .error "unbound variable"
  | some [.integer left, .integer right] =>
    if operator == "add" then
      if -1000000000 ≤ left && left ≤ 1000000000 && -1000000000 ≤ right && right ≤ 1000000000 then
        .ok (.integer (left + right))
      else .error "integer outside probe bound"
    else if operator == "equal" then .ok (.atom (if left == right then "true" else "false"))
    else .error "unsupported builtin arguments"
  | some [left, right] =>
    if operator == "equal" then .ok (.atom (if left == right then "true" else "false"))
    else .error "unsupported builtin arguments"
  | _ => .error "unsupported builtin arguments"

/-- Within the supported operand bound, the addition oracle returns the exact
mathematical integer sum. -/
public theorem builtin_add (left right : Int)
    (leftLower : -1000000000 ≤ left) (leftUpper : left ≤ 1000000000)
    (rightLower : -1000000000 ≤ right) (rightUpper : right ≤ 1000000000) :
    builtin "add" (some [.integer left, .integer right]) = .ok (.integer (left + right)) := by
  simp [builtin, leftLower, leftUpper, rightLower, rightUpper]

@[expose] public def own (config : Config) (p : Process) : List (Branch Config Event String) :=
  match p.status with
  | .done _ => []
  | .running => match p.code with
    | .self name :: rest =>
      [.step (.self p.pid) (update config {p with env := (name, .pid p.pid) :: p.env, code := rest})]
    | .spawn name child :: rest =>
      let parent := {p with env := (name, .pid config.nextPid) :: p.env, code := rest}
      let childProcess : Process := ⟨config.nextPid, p.env, child, [], [], .running⟩
      [.step (.spawn p.pid config.nextPid)
        {nextPid := config.nextPid + 1, processes := (replace p.pid parent config.processes) ++ [childProcess]}]
    | .builtin name operator arguments :: rest =>
      match builtin operator (values p.env arguments) with
      | .error reason => [.unsupported reason]
      | .ok result =>
        [.step (.builtin p.pid) (update config {p with env := (name, result) :: p.env, code := rest})]
    | .send name dest msg :: rest =>
      match value p.env dest, value p.env msg with
      | none, _ => [.unsupported "unbound variable"]
      | _, none => [.unsupported "unbound variable"]
      | some (.pid target), some message =>
        let parent := {p with env := (name, message) :: p.env, code := rest}
        [.step (.send p.pid target message) (enqueue (update config parent) p.pid target message)]
      | _, _ => [.unsupported "send destination is not a PID"]
    | .receive name pattern :: rest =>
      let chosen : Option (Value × List Value) ⊕ String := match pattern with
        | .any => .inl (select (fun _ => true) p.mailbox)
        | .equals expr => match value p.env expr with
          | some expected => .inl (select (fun message => message == expected) p.mailbox)
          | none => .inr "unbound variable"
      match chosen with
      | .inr reason => [.unsupported reason]
      | .inl none => []
      | .inl (some (message, remaining)) =>
        [.step (.receive p.pid message) (update config
          {p with env := (name, message) :: p.env, code := rest, mailbox := remaining})]
    | [.returnValue expr] => match value p.env expr with
      | none => [.unsupported "unbound variable"]
      | some v => [.step (.exit p.pid v) (update config {p with code := [], status := .done v})]
    | _ => [.unsupported "unsupported or malformed instruction"]

@[expose] public def handle (config : Config) (p : Process) : List (Branch Config Event String) :=
  match p.status, p.queue with
  | .running, (source, message) :: rest =>
    [.step (.handle p.pid source message)
      (update config {p with queue := rest, mailbox := p.mailbox ++ [message]})]
  | _, _ => []

/-- Spawn advances the parent and creates a child with the parent's old lexical
environment; the new PID binding is visible only in the parent. -/
public theorem own_spawn (config : Config) (p : Process) (name : String)
    (child rest : List Instruction) (running : p.status = .running)
    (code : p.code = .spawn name child :: rest) :
    own config p = [.step (.spawn p.pid config.nextPid)
      {nextPid := config.nextPid + 1,
       processes := (replace p.pid {p with env := (name, .pid config.nextPid) :: p.env, code := rest}
         config.processes) ++ [⟨config.nextPid, p.env, child, [], [], .running⟩]}] := by
  simp [own, running, code]

/-- Handling a signal removes exactly the FIFO head and appends its message
behind the already handled mailbox contents. -/
public theorem handle_fifo (config : Config) (p : Process) (source : Nat) (message : Value)
    (rest : List (Nat × Value)) (running : p.status = .running)
    (queue : p.queue = (source, message) :: rest) :
    handle config p = [.step (.handle p.pid source message)
      (update config {p with queue := rest, mailbox := p.mailbox ++ [message]})] := by
  simp [handle, running, queue]

@[expose] public def choices (config : Config) : List (Branch Config Event String) :=
  config.processes.flatMap fun process => own config process ++ handle config process

@[expose] public def finished (config : Config) : Bool :=
  config.processes.all fun p => match p.status with | .running => false | .done _ => true

@[expose] public def oracle : Machine Config Event String where
  finished := finished
  steps := choices

/-- The declarative scheduler can choose either the process's own step or the
oldest signal-handling step, for every process in the configuration. -/
public inductive Enabled (config : Config) : Branch Config Event String → Prop where
  | own (process branch) : process ∈ config.processes → branch ∈ own config process → Enabled config branch
  | handle (process branch) : process ∈ config.processes → branch ∈ handle config process → Enabled config branch

/-- The concrete oracle enumerates every declaratively enabled branch and no
other branch. The meaning of the per-process operations is defined above. -/
public theorem choices_iff_enabled (config : Config) (branch : Branch Config Event String) :
    branch ∈ choices config ↔ Enabled config branch := by
  simp only [choices, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨process, member, ownStep | handleStep⟩
    · exact .own process branch member ownStep
    · exact .handle process branch member handleStep
  · intro enabled
    cases enabled with
    | own process _ member step => exact ⟨process, member, Or.inl step⟩
    | handle process _ member step => exact ⟨process, member, Or.inr step⟩

/-- The generic bounded-enumeration theorem applies to this concrete oracle. -/
public theorem concrete_explore_iff (fuel : Nat) (config : Config) (trace : List Event)
    (outcome : ConcurrentReference.Outcome Config Event String) :
    outcome ∈ explore oracle fuel config trace ↔ Derives oracle fuel config trace outcome :=
  explore_iff_derives oracle fuel config trace outcome

end Lynx.Shen.ConcurrentMachine
