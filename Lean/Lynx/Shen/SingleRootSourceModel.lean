module

public import Lynx.Shen.SingleRootStartup

/-! A constrained source-shaped model of the `cc.*` single-root clauses. This
Lean model is not a proof of the semantics of executing the Shen source. -/

namespace Lynx.Shen.SingleRootSourceModel
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference
open Lynx.Shen.ConcurrentRefinement Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSafety

/-- Source-style recursive lookup, with the first binding winning. -/
@[expose] public def lookup (name : String) : Env → Option Value
  | [] => none
  | (key, value) :: rest => if name == key then some value else lookup name rest

@[expose] public def eval (env : Env) : Expr → Option Value
  | .literal v => some v
  | .variable name => lookup name env

public theorem lookup_eq (name : String) (env : Env) : lookup name env = value env (.variable name) := by
  induction env with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, v⟩
    simp only [lookup, value, List.find?_cons] at *
    cases h : name == key <;> simp_all [BEq.beq, eq_comm]

public theorem eval_eq (env : Env) (expression : Expr) : eval env expression = value env expression := by
  cases expression <;> simp [eval, value, lookup_eq]

/-- Source-style first-match selection, retaining skipped messages. -/
@[expose] public def selectAtom (pattern : String) : List Value → Option (Value × List Value)
  | [] => none
  | value :: rest =>
    if value = .atom pattern then some (value, rest)
    else (selectAtom pattern rest).map fun (chosen, remaining) => (chosen, value :: remaining)

/-- On representable values, structural equality against a source atom is
exactly the reference machine's Boolean match. -/
public theorem atom_comparison (pattern : String) (message : Value) :
    (message == .atom pattern) = decide (message = .atom pattern) := by
  rw [value_beq_atom]
  cases message with
  | atom name =>
    by_cases h : name = pattern <;> simp [h]
  | integer _ => simp
  | pid _ => simp

public theorem selectAtom_eq (pattern : String) (mailbox : List Value) :
    selectAtom pattern mailbox = select (fun value => value == .atom pattern) mailbox := by
  induction mailbox with
  | nil => rfl
  | cons value rest ih => simp only [selectAtom, select, atom_comparison, decide_eq_true_eq, ih]

/-- The restricted form of `cc.own`; other source instructions are excluded by
its correctness theorem's safety and literal-pattern premises. -/
@[expose] public def sourceOwn : LocalState → List (Event × LocalState)
  | .live env (.self name :: rest) queue mailbox =>
    [(.self 0, .live ((name, .pid 0) :: env) rest queue mailbox)]
  | .live env (.send name (.literal (.pid 0)) (.literal message) :: rest) queue mailbox =>
    [(.send 0 0 message, .live ((name, message) :: env) rest (queue ++ [message]) mailbox)]
  | .live env (.receive name (.equals (.literal (.atom pattern))) :: rest) queue mailbox =>
    match selectAtom pattern mailbox with
    | none => []
    | some (message, remaining) => [(.receive 0 message, .live ((name, message) :: env) rest queue remaining)]
  | .live env [.returnValue expression] queue mailbox =>
    match eval env expression with
    | none => []
    | some result => [(.exit 0 result, .stopped env queue mailbox result)]
  | _ => []

/-- FIFO handling is independent of the root's own instruction. -/
@[expose] public def sourceHandle : LocalState → List (Event × LocalState)
  | .live env code (message :: queue) mailbox =>
    [(.handle 0 0 message, .live env code queue (mailbox ++ [message]))]
  | _ => []

@[expose] public def sourceSteps (logical : LocalState) : List (Event × LocalState) :=
  sourceOwn logical ++ sourceHandle logical

@[expose] public def refBranch (transition : Event × LocalState) : Branch Config Event String :=
  .step transition.1 (reference transition.2)

public theorem sourceHandle_eq (env : Env) (code : List Instruction) (queue mailbox : List Value) :
    (sourceHandle (.live env code queue mailbox)).map refBranch =
      handle (machine env code queue mailbox) (process env code queue mailbox) := by
  cases queue with
  | nil => simp [sourceHandle, handle, process]
  | cons message queue => simp [sourceHandle, refBranch, reference, handle_reference]

/-- Exact source-style own transitions for checked code with atom receives. -/
public theorem sourceOwn_eq {env : Env} {code : List Instruction} (safe : Safe env code)
    (atomReceives : ∀ name pattern rest, code = .receive name (.equals (.literal pattern)) :: rest →
      ∃ atom, pattern = .atom atom) (queue mailbox : List Value) :
    (sourceOwn (.live env code queue mailbox)).map refBranch =
      own (machine env code queue mailbox) (process env code queue mailbox) := by
  cases safe with
  | self env name rest tail =>
    simp [sourceOwn, refBranch, reference, own, update, replace, machine, process]
  | send env name message rest tail =>
    simpa [sourceOwn, refBranch, reference] using
      (self_send_reference env name rest queue mailbox message).symm
  | receive env name expected rest tail =>
    obtain ⟨pattern, rfl⟩ := atomReceives name expected rest rfl
    cases found : select (fun value => value == .atom pattern) mailbox with
    | none => simp [sourceOwn, selectAtom_eq, found, own, value, process]
    | some pair =>
      rcases pair with ⟨message, remaining⟩
      simpa [sourceOwn, selectAtom_eq, found, refBranch, reference] using
        (receive_reference env name rest queue mailbox (.atom pattern) message remaining found).symm
  | returnValue env expression result found =>
    simp [sourceOwn, eval_eq, found, refBranch, reference, own, update, replace, machine, process]

/-- Complete ordered transition lists agree at all safe root states in this
literal-atom subset, including simultaneous receive and signal handling. -/
public theorem sourceSteps_eq {env : Env} {code : List Instruction} (safe : Safe env code)
    (atomReceives : ∀ name pattern rest, code = .receive name (.equals (.literal pattern)) :: rest →
      ∃ atom, pattern = .atom atom) (queue mailbox : List Value) :
    (sourceSteps (.live env code queue mailbox)).map refBranch =
      choices (reference (.live env code queue mailbox)) := by
  simp only [sourceSteps, List.map_append, sourceOwn_eq safe atomReceives, sourceHandle_eq,
    reference, choices, machine, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Every source-shaped step is a supported logical transition, retaining the
actual successor state rather than merely its serialized representation. -/
public theorem sourceStep_fragment {env : Env} {code : List Instruction} (safe : Safe env code)
    (atomReceives : ∀ name pattern rest, code = .receive name (.equals (.literal pattern)) :: rest →
      ∃ atom, pattern = .atom atom) (queue mailbox : List Value) (action : Event) (next : LocalState)
    (member : (action, next) ∈ sourceSteps (.live env code queue mailbox)) :
    FragmentStep (.live env code queue mailbox) action next := by
  simp only [sourceSteps, List.mem_append] at member
  rcases member with ownChoice | handleChoice
  · cases safe with
    | self env name rest tail =>
      simp [sourceOwn] at ownChoice
      obtain ⟨rfl, rfl⟩ := ownChoice
      exact .self ..
    | send env name message rest tail =>
      simp [sourceOwn] at ownChoice
      obtain ⟨rfl, rfl⟩ := ownChoice
      exact .send ..
    | receive env name expected rest tail =>
      obtain ⟨pattern, rfl⟩ := atomReceives name expected rest rfl
      cases found : selectAtom pattern mailbox with
      | none => simp [sourceOwn, found] at ownChoice
      | some pair =>
        rcases pair with ⟨selected, remaining⟩
        simp [sourceOwn, found] at ownChoice
        obtain ⟨rfl, rfl⟩ := ownChoice
        exact .receive _ _ _ _ _ _ _ _ (by simpa [selectAtom_eq] using found)
    | returnValue env expression result found =>
      simp [sourceOwn, eval_eq, found] at ownChoice
      obtain ⟨rfl, rfl⟩ := ownChoice
      exact .returnValue _ _ _ _ _ found
  · cases queue with
    | nil => simp [sourceHandle] at handleChoice
    | cons message queue =>
      simp [sourceHandle] at handleChoice
      obtain ⟨rfl, rfl⟩ := handleChoice
      exact .handle ..

/-- Conversely, each logical fragment step is enumerated by the source-shaped
scheduler under the same literal-atom boundary. -/
public theorem fragment_sourceStep {env : Env} {code : List Instruction} (safe : Safe env code)
    (atomReceives : ∀ name pattern rest, code = .receive name (.equals (.literal pattern)) :: rest →
      ∃ atom, pattern = .atom atom) (queue mailbox : List Value) (action : Event) (next : LocalState)
    (step : FragmentStep (.live env code queue mailbox) action next) :
    (action, next) ∈ sourceSteps (.live env code queue mailbox) := by
  cases step with
  | self => simp [sourceSteps, sourceOwn]
  | send => simp [sourceSteps, sourceOwn]
  | handle => simp [sourceSteps, sourceHandle]
  | receive env name rest queue mailbox expected selected remaining found =>
    obtain ⟨pattern, rfl⟩ := atomReceives name expected rest rfl
    simp [sourceSteps, sourceOwn, selectAtom_eq, found]
  | returnValue env queue mailbox expression result found =>
    simp [sourceSteps, sourceOwn, eval_eq, found]

/-- The source-shaped root is blocked exactly when the compiled Lynx root
has no enabled transition, under the checked fragment assumptions. -/
public theorem sourceStuck_iff (env : Env) (code : List Instruction) (safe : Safe env code)
    (atomReceives : ∀ name pattern rest, code = .receive name (.equals (.literal pattern)) :: rest →
      ∃ atom, pattern = .atom atom) (queue mailbox : List Value) :
    sourceSteps (.live env code queue mailbox) = [] ↔
      (runtime (.live env code queue mailbox)).successors = [] := by
  constructor
  · intro none
    cases found : (runtime (.live env code queue mailbox)).successors with
    | nil => rfl
    | cons first rest =>
      rcases first with ⟨actual, target⟩
      have step : Lynx.Concurrent.Step (runtime (.live env code queue mailbox)) actual target := by
        rw [Lynx.Concurrent.Step, found]
        simp
      obtain ⟨action, next, fragment, _, _, _⟩ := step_reverse env code queue mailbox safe actual target step
      have member := fragment_sourceStep safe atomReceives queue mailbox action next fragment
      rw [none] at member
      simp at member
  · intro none
    cases found : sourceSteps (.live env code queue mailbox) with
    | nil => rfl
    | cons first rest =>
      rcases first with ⟨action, next⟩
      have member : (action, next) ∈ sourceSteps (.live env code queue mailbox) := by rw [found]; simp
      have fragment := sourceStep_fragment safe atomReceives queue mailbox action next member
      have step := (step_forward fragment).2
      simp [Lynx.Concurrent.Step, none] at step

/-- The source model's receive patterns remain atoms in every continuation. -/
public inductive AtomCode : List Instruction → Prop where
  | returnValue (expression) : AtomCode [.returnValue expression]
  | self (name rest) : AtomCode rest → AtomCode (.self name :: rest)
  | send (name message rest) : AtomCode rest →
      AtomCode (.send name (.literal (.pid 0)) (.literal message) :: rest)
  | receive (name pattern rest) : AtomCode rest →
      AtomCode (.receive name (.equals (.literal (.atom pattern))) :: rest)

@[expose] public def AtomState : LocalState → Prop
  | .live _ code _ _ => AtomCode code
  | .stopped .. => True

public theorem AtomCode.head {code : List Instruction} (atoms : AtomCode code)
    (name : String) (pattern : Value) (rest : List Instruction)
    (equal : code = .receive name (.equals (.literal pattern)) :: rest) :
    ∃ atom, pattern = .atom atom := by
  cases atoms <;> cases equal
  exact ⟨_, rfl⟩

public theorem FragmentStep.atoms {first last action} (step : FragmentStep first action last)
    (atoms : AtomState first) : AtomState last := by
  cases step with
  | self => cases atoms with | self _ _ tail => exact tail
  | send => cases atoms with | send _ _ _ tail => exact tail
  | receive => cases atoms with | receive _ _ _ tail => exact tail
  | handle => exact atoms
  | returnValue => trivial

/-- Finite paths of the source-shaped model. -/
public inductive SourceRun : LocalState → List Event → LocalState → Prop where
  | refl (state) : SourceRun state [] state
  | step {first next last : LocalState} {action : Event} {events : List Event} :
      (action, next) ∈ sourceSteps first → SourceRun next events last →
      SourceRun first (action :: events) last

/-- Every source-shaped finite run from a safe atom program is a reference
fragment run, and thus inherits the proved runtime forward simulation. -/
public theorem sourceRun_fragment {first last actions} (run : SourceRun first actions last) :
    SafeState first → AtomState first → FragmentRun first actions last := by
  induction run with
  | refl state => intro _ _; exact .refl state
  | @step first next last action events member tail ih =>
    intro safe atoms
    cases first with
    | stopped env queue mailbox result => simp [sourceSteps, sourceOwn, sourceHandle] at member
    | live env code queue mailbox =>
      have fragment := sourceStep_fragment safe (AtomCode.head atoms) queue mailbox _ _ member
      exact .step fragment (ih (FragmentStep.safe fragment safe) (FragmentStep.atoms fragment atoms))

/-- Every logical fragment run also exists in the source-shaped model. -/
public theorem fragment_sourceRun {first last actions} (run : FragmentRun first actions last) :
    SafeState first → AtomState first → SourceRun first actions last := by
  induction run with
  | refl state => intro _ _; exact .refl state
  | @step first next last action events fragment tail ih =>
    intro safe atoms
    cases first with
    | stopped env queue mailbox result => cases fragment
    | live env code queue mailbox =>
      have member := fragment_sourceStep safe (AtomCode.head atoms) queue mailbox _ _ fragment
      exact .step member (ih (FragmentStep.safe fragment safe) (FragmentStep.atoms fragment atoms))

/-- The two finite-run relations coincide on safe atom programs. -/
public theorem sourceRun_iff_fragment {first last actions} (safe : SafeState first) (atoms : AtomState first) :
    SourceRun first actions last ↔ FragmentRun first actions last :=
  ⟨fun run => sourceRun_fragment run safe atoms, fun run => fragment_sourceRun run safe atoms⟩

/-- A checked bounded oracle verdict applies to every terminal source-shaped
run; cutoffs, deadlocks and unsupported leaves cannot establish the verdict. -/
public theorem sourceRun_verdict {first last actions} (run : SourceRun first actions last)
    (safe : SafeState first) (atoms : AtomState first)
    {outcome : Lynx.Outcome Lynx.Term} (terminal : Lynx.Concurrent.Terminal (runtime last) outcome)
    (fuel : Nat) (property : Config → Bool)
    (checked : Lynx.Shen.SingleRootVerdict.check fuel (reference first) property = true) :
    ∃ env queue mailbox result, outcome = .ok (term result) ∧
      property (reference (.stopped env queue mailbox result)) = true :=
  Lynx.Shen.SingleRootVerdict.verdict_terminal_run (sourceRun_fragment run safe atoms) safe terminal
    fuel [] property (Lynx.Shen.SingleRootVerdict.check_sound checked)

/-- Every source-shaped run from a safe atom program has a corresponding
actual Lynx run with exactly the mapped event trace. -/
public theorem sourceRun_runtime {first last actions} (run : SourceRun first actions last)
    (safe : SafeState first) (atoms : AtomState first) :
    Lynx.Concurrent.Run (runtime first) (actions.map event) (runtime last) :=
  (run_forward (sourceRun_fragment run safe atoms)).2.1

end Lynx.Shen.SingleRootSourceModel


