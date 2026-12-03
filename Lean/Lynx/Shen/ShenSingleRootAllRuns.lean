module

public import Lynx.Shen.SingleRootJson
public import Lynx.Term
public import Lynx.Term.Runner

/-! A standalone audit of the admitted single-root JSON fragment. The JSON
decoder and the bounded reference verdict are Lean definitions, not a proof of
the separate executable Shen implementation or the production decoder. -/

namespace Lynx.Shen.ShenSingleRootAllRuns

open Lean Lynx Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootJson Lynx.Shen.SingleRootVerdict
open Lynx.Shen.SingleRootCoreScheduler Lynx.Shen.SingleRootStartup

/-- A matching literal enables exactly one receive transition. -/
public theorem matching_receiving_successors (message result : String) :
    (receiving message message result).successors =
      [(.receive [] (.atom message),
        runtime (.live [("$receive", .atom message)]
          [.returnValue (.literal (.atom result))] [] []))] := by
  have found : select (fun value => value == Value.atom message) [Value.atom message] =
      some (Value.atom message, []) := by simp [select, value_beq_atom]
  rw [receiving, Lynx.Shen.SingleRootSafety.root_successors, Task.transitions,
    source_receive_task message result [] [Value.atom message] (.atom message) [] found]
  simp [Task.handle, Task.choices, Task.root, State.process, State.record, state, record,
    Transition.apply, runtime, compile, value, term]
  exact normalize_state [] []

/-- The remaining literal return also has only one possible successor. -/
public theorem literal_return_successors (message result : String) :
    (runtime (.live [("$receive", .atom message)]
      [.returnValue (.literal (.atom result))] [] [])).successors =
      [(.exit [] (.atom "normal"), returned [] [] (.atom result))] := by
  rw [runtime, Lynx.Shen.SingleRootSafety.root_successors]
  simp [compile, value, term, Task.transitions, Task.own, Task.handle, Task.choices,
    Task.root, Task.returned, Task.ended, State.process, State.record, state, record, returned]

/-- For a matching literal all terminal executions return the literal result. -/
public theorem matching_terminal (message result : String) {events last outcome}
    (run : Run (.start {} (translated message message result) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) : outcome = .ok (.atom result) := by
  obtain ⟨_, _, receivingRun⟩ := startup_forced message message result run terminal
  obtain ⟨_, _, returnRun⟩ := run_unique (matching_receiving_successors message result) receivingRun terminal
  obtain ⟨_, _, finalRun⟩ := run_unique (literal_return_successors message result) returnRun terminal
  have finalTerminal := returned_terminal [] [] (.atom result)
  cases finalRun with
  | refl => simpa [term] using terminal.outcome_eq.symm.trans finalTerminal.outcome_eq
  | step step _ =>
    have none := finalTerminal.successors_eq_nil
    simp [Step, none] at step

/-- The admitted JSON shape with equal pattern and message and literal `true`
has exactly the successful outcome used by concurrent `expects` laws. -/
public theorem decoded_matching_true {request moduleName functionName core code source}
    (decoded : decode request moduleName functionName = some (core, code))
    (denoted : denote core = some source)
    (message : String)
    (shape : code = [.self "$self",
      .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
      .receive "$receive" (.equals (.literal (.atom message))),
      .returnValue (.literal (.atom "true"))])
    {events last outcome}
    (run : Run (.start {} source (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    outcome = .ok Term.true := by
  obtain ⟨m, p, r, coreEq, codeEq, _, _⟩ := root_prefix (decode_lower decoded) {} rfl
  rw [codeEq] at shape
  simp at shape
  rcases shape with ⟨rfl, rfl, rfl⟩
  have sourceEq : source = translated p p "true" := by
    exact Option.some.inj (denoted.symm.trans coreEq)
  subst source
  exact matching_terminal p "true" run terminal

/-- In particular the Lean Runner returns true for every list of scheduling
choices, provided the decoded Core is the source denotation. -/
public theorem decoded_matching_runner_true {request moduleName functionName core code source}
    (decoded : decode request moduleName functionName = some (core, code))
    (denoted : denote core = some source)
    (message : String)
    (shape : code = [.self "$self",
      .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
      .receive "$receive" (.equals (.literal (.atom message))),
      .returnValue (.literal (.atom "true"))])
    (choices : List ScheduleChoice) :
    (source.run {} choices).1 = .ok Term.true := by
  obtain ⟨events, last, run, terminal⟩ := source.run_reaches {} choices
  exact decoded_matching_true decoded denoted message shape run terminal

/-- Once the sole message has been delivered, a different literal pattern
leaves the infinite receive blocked, with the message still in its mailbox. -/
public theorem nonmatching_receiving_terminal (message pattern result : String)
    (different : message ≠ pattern) :
    Terminal (receiving message pattern result) .deadlock := by
  have missing : select (fun value => value == Value.atom pattern) [Value.atom message] = none := by
    simp [select, value_beq_atom, different]
  have waiting := source_receive_wait pattern result [] [Value.atom message] missing
  apply Terminal.stuck
  rw [receiving, Lynx.Shen.SingleRootSafety.root_successors, Task.transitions, waiting]
  simp [Task.handle, Task.choices, Task.root, State.process, State.record, state, record]

/-- Every terminal run of a nonmatching program blocks at that same receive;
the infinite timeout cannot take its `after` branch. -/
public theorem nonmatching_terminal (message pattern result : String)
    (different : message ≠ pattern)
    {events last outcome}
    (run : Run (.start {} (translated message pattern result) (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    last = receiving message pattern result ∧ outcome = .deadlock := by
  obtain ⟨tail, _, remaining⟩ := startup_forced message pattern result run terminal
  have blocked := nonmatching_receiving_terminal message pattern result different
  cases remaining with
  | refl => exact ⟨rfl, terminal.outcome_eq.symm.trans blocked.outcome_eq⟩
  | step step _ =>
    have none := blocked.successors_eq_nil
    simp [Step, none] at step

/-- The exact result expected of a successful concurrent law. -/
@[expose] public def acceptsTrue (config : Lynx.Shen.ConcurrentMachine.Config) : Bool :=
  config.processes.all fun process => decide (process.status = .done (.atom "true"))

/-- A kernel-checked reference verdict for the exact decoded instructions
transfers to every terminal actual run. The source denotation is an explicit
premise: decoding alone does not establish translator correctness. -/
public theorem decoded_terminal_true {request moduleName functionName core code source}
    (decoded : decode request moduleName functionName = some (core, code))
    (denoted : denote core = some source)
    (fuel : Nat)
    (checked : check fuel (reference (.live [] code [] [])) acceptsTrue = true)
    {events last outcome}
    (run : Run (.start {} source (fun _ _ => 0)) events last)
    (terminal : Terminal last outcome) :
    outcome = .ok (.atom "true") := by
  obtain ⟨env, queue, mailbox, value, eq, accepted⟩ :=
    decoded_universal decoded source denoted fuel acceptsTrue checked run terminal
  have valueEq : value = .atom "true" := by
    simpa [acceptsTrue, reference] using accepted
  simpa [valueEq, term] using eq

/-- Every schedule selected by the executable Lean runner is covered by the
same all-terminal-runs theorem, for the fresh zero-elapsed environment. -/
public theorem decoded_runner_true {request moduleName functionName core code source}
    (decoded : decode request moduleName functionName = some (core, code))
    (denoted : denote core = some source)
    (fuel : Nat)
    (checked : check fuel (reference (.live [] code [] [])) acceptsTrue = true)
    (choices : List ScheduleChoice) :
    (source.run {} choices).1 = .ok (.atom "true") := by
  obtain ⟨events, last, run, terminal⟩ := source.run_reaches {} choices
  exact decoded_terminal_true decoded denoted fuel checked run terminal

end Lynx.Shen.ShenSingleRootAllRuns

#print axioms Lynx.Shen.ShenSingleRootAllRuns.matching_terminal
#print axioms Lynx.Shen.ShenSingleRootAllRuns.nonmatching_terminal
#print axioms Lynx.Shen.ShenSingleRootAllRuns.decoded_matching_true
#print axioms Lynx.Shen.ShenSingleRootAllRuns.decoded_matching_runner_true
#print axioms Lynx.Shen.ShenSingleRootAllRuns.decoded_runner_true
