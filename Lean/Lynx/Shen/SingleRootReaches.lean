module

public import Lynx.Shen.SingleRootSourceModel
public import Lynx.Shen.SingleRootCoreScheduler
public import Lynx.Shen.SingleRootJson

/-! A bounded reference terminal witness transports to the actual generated
single-root Result. This does not prove executable Shen or Core JSON decoding. -/
namespace Lynx.Shen.SingleRootReaches

open Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSafety Lynx.Shen.SingleRootVerdict
open Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootCoreScheduler Lynx.Shen.SingleRootSourceModel

/-- Any reference run reaching a stopped state begins with the forced self,
send, and FIFO signal-delivery steps. -/
public theorem terminal_fragment_prefix (message pattern result : String)
    {actions : List ConcurrentMachine.Event} {env : Env} {queue mailbox : List Value} {value : Value}
    (run : FragmentRun (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) actions (.stopped env queue mailbox value)) :
    ∃ tail, actions = [.self 0, .send 0 0 (.atom message), .handle 0 0 (.atom message)] ++ tail ∧
      FragmentRun (.live [("$send", .atom message), ("$self", .pid 0)]
        [.receive "$receive" (.equals (.literal (.atom pattern))),
          .returnValue (.literal (.atom result))] [] [.atom message]) tail
        (.stopped env queue mailbox value) := by
  cases run with
  | step first tail =>
    cases first
    cases tail with
    | step second tail =>
      cases second
      cases tail with
      | step third tail =>
        cases third with
        | handle => exact ⟨_, rfl, tail⟩
        | receive _ _ _ _ _ _ _ _ found => simp [select] at found

private theorem append_run {α : Type} {first middle last : Lynx.Concurrent.Config α}
    {left right : List Lynx.Concurrent.Event} (prefixRun : Run first left middle)
    (tailRun : Run middle right last) : Run first (left ++ right) last := by
  induction prefixRun with
  | refl => exact tailRun
  | step step _ ih => exact .step step (ih tailRun)

/-- A finite reference fragment suffix starting at the receiving phase lifts
into a source Result run ending in the corresponding returned root state. -/
public theorem fragment_terminal_source (message pattern result : String)
    {actions : List ConcurrentMachine.Event} {env : Env} {queue mailbox : List Value} {value : Value}
    (run : FragmentRun (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) actions (.stopped env queue mailbox value)) :
    ∃ actualEvents, actualEvents = .internal [] :: actions.map event ∧
      Run (.start {} (translated message pattern result) (fun _ _ => 0)) actualEvents
        (runtime (.stopped env queue mailbox value)) ∧
      Terminal (runtime (.stopped env queue mailbox value)) (.ok (term value)) := by
  obtain ⟨tail, traceEq, fragment⟩ := terminal_fragment_prefix message pattern result run
  let phaseState : LocalState := .live [("$send", .atom message), ("$self", .pid 0)]
    [.receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))]
    [] [.atom message]
  have phase : Phase phaseState
      (.running (state [] [.atom message]) [([], Task.root (sourceReceive pattern result))] none false) :=
    .receiving ..
  obtain ⟨target, actual, finalPhase⟩ := phase_run_forward fragment _ phase
  cases finalPhase with
  | compiled _ =>
    exact ⟨[.internal [], .internal [], .send [] [] (.atom message),
      .handle [] ⟨[], .message (.atom message)⟩] ++ tail.map event,
      by simp [traceEq, event, term],
      append_run (translated_receive_prefix message pattern result) actual,
      returned_terminal queue mailbox value⟩

/-- A witness accepts only a finished single-root state whose returned value
satisfies the predicate. Deadlock, unsupported branches, and cutoff do not
provide witnesses. -/
@[expose] public def goalLeaf (goal : Value → Bool) : ConcurrentReference.Outcome Config ConcurrentMachine.Event String → Bool
  | .terminal { processes := [{ status := .done value, .. }], .. } _ => goal value
  | _ => false

@[expose] public def witness (fuel : Nat) (initial : Config) (goal : Value → Bool) : Bool :=
  (explore oracle fuel initial []).any (goalLeaf goal)

/-- A positive bounded reference witness gives an actual terminal run of the
generated source Result and a value satisfying the requested predicate. -/
public theorem witness_reachable (message pattern result : String) (fuel : Nat) (goal : Value → Bool)
    (found : witness fuel (reference (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] [])) goal = true) :
    ∃ value, Lynx.reachable (translated message pattern result) (.ok (term value)) ∧ goal value = true := by
  unfold witness at found
  obtain ⟨leaf, member, accepted⟩ := List.any_eq_true.mp found
  cases leaf with
  | deadlock => simp [goalLeaf] at accepted
  | cutoff => simp [goalLeaf] at accepted
  | blocked => simp [goalLeaf] at accepted
  | terminal target trace =>
    obtain ⟨actions, referenceRun, finished⟩ := terminal_leaf_run
      ((concrete_explore_iff fuel _ [] _).1 member)
    let initial : LocalState := .live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []
    have supported : SupportedState initial := .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
    obtain ⟨final, equal, fragment, _⟩ := oracle_run_complete referenceRun initial rfl supported
    cases final with
    | live env code queue mailbox =>
      rw [← equal] at finished
      simp [reference, machine, process, ConcurrentMachine.finished] at finished
    | stopped env queue mailbox value =>
      rw [← equal] at accepted
      have goalValue : goal value = true := by simpa [goalLeaf, reference] using accepted
      obtain ⟨events, _, actual, terminal⟩ := fragment_terminal_source message pattern result fragment
      exact ⟨value, Lynx.reachable_of_run (translated message pattern result) actual terminal, goalValue⟩

/-- If the goal predicate identifies one concrete value, a bounded reference
witness proves the actual `Lynx.reachable` proposition for that outcome. -/
public theorem witness_reaches (message pattern result : String) (fuel : Nat)
    (goal : Value → Bool) (expected : Value)
    (exactGoal : ∀ value, goal value = true → value = expected)
    (found : witness fuel (reference (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] [])) goal = true) :
    Lynx.reachable (translated message pattern result) (.ok (term expected)) := by
  obtain ⟨value, reached, accepted⟩ := witness_reachable message pattern result fuel goal found
  rw [exactGoal value accepted] at reached
  exact reached

/-- The same reachability claim for a successfully decoded JSON AST, provided
the caller relates its denotation to the program under consideration. -/
public theorem decoded_witness_reaches {request moduleName functionName core code}
    (decoded : Lynx.Shen.SingleRootJson.decode request moduleName functionName = some (core, code))
    (source : Lynx.Result Lynx.Term) (denoted : denote core = some source)
    (fuel : Nat) (goal : Value → Bool) (expected : Value)
    (exactGoal : ∀ value, goal value = true → value = expected)
    (found : witness fuel (reference (.live [] code [] [])) goal = true) :
    Lynx.reachable source (.ok (term expected)) := by
  have lowered := Lynx.Shen.SingleRootJson.decode_lower decoded
  obtain ⟨message, pattern, result, sourceEq, codeEq, _, _⟩ :=
    root_prefix lowered ({} : Lynx.Environment) rfl
  rw [denoted] at sourceEq
  have sourceEq : source = translated message pattern result := Option.some.inj sourceEq
  subst source
  subst code
  exact witness_reaches message pattern result fuel goal expected exactGoal found

end Lynx.Shen.SingleRootReaches


