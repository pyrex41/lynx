module

public import Lynx.Modules.Erlang.lists

/-! Exact membership in a finite list of closed functions justifies checking
one proof branch for each listed function. -/

namespace Lynx.Shen.ClosedCallbacks

open Lynx

public structure Callback where
  external : Bool
  moduleName : String
  functionName : String
  arity : Nat
  deriving DecidableEq

@[expose] public def Callback.term (callback : Callback) : Term :=
  .function callback.external callback.moduleName callback.functionName callback.arity #[]

/-- Successful membership determines the entire function term when the listed
candidate has no captures. -/
public theorem member_sound (callback : Term) (candidates : List Callback)
    (member : Erlang.lists.«member/2» callback (Term.list (candidates.map Callback.term)) =
      .ok Term.true) :
    ∃ candidate ∈ candidates, callback = candidate.term := by
  induction candidates with
  | nil => simp [Term.list, Erlang.lists.«member/2», Term.true, Term.false] at member
  | cons candidate rest ih =>
    change Erlang.lists.«member/2» callback
      (.cons candidate.term (Term.list (rest.map Callback.term))) = .ok Term.true at member
    simp only [Erlang.lists.«member/2», Term.equalExact_eq_decide, decide_eq_true_eq] at member
    split at member
    next same =>
      exact ⟨candidate, List.mem_cons_self ..,
        (Term.compareExact_eq_closed_function callback candidate.external
          candidate.moduleName candidate.functionName candidate.arity).mp same⟩
    next _ =>
      obtain ⟨found, inRest, equal⟩ := ih member
      exact ⟨found, List.mem_cons_of_mem _ inRest, equal⟩

/-- Checking all listed branches covers every callback satisfying the premise. -/
public theorem cases_sound (callback : Term) (candidates : List Callback)
    {property : Term → Prop}
    (member : Erlang.lists.«member/2» callback (Term.list (candidates.map Callback.term)) =
      .ok Term.true)
    (branches : ∀ candidate ∈ candidates, property candidate.term) : property callback := by
  obtain ⟨candidate, included, rfl⟩ := member_sound callback candidates member
  exact branches candidate included

end Lynx.Shen.ClosedCallbacks
