module

import Lynx.Shen.ApplyMapList
import Erlang.higher_order
import Erlang.program
public meta import LynxTest.ProofAudit

namespace Erlang.higher_order.applyMapBridge

open Lynx

private def fixtureCallbackReturns (callback input output : Term) : Prop :=
  (callback = .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[] ∧
    output = input) ∨
  (callback = .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∧
    output = .tuple #[input])

private def fixtureMapEval (depth : Nat) (callback : Term) (input : Term) :
    Except Exception Term :=
  Erlang.higher_order.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth) input callback

private def fixtureCallbackEval (depth : Nat) (callback input : Term) :
    Except Exception Term :=
  (Dispatcher.ofTable Erlang.program.fun_table depth).pure callback #[input]

private theorem proper_list_implies_structural (input : Term)
    (proper : Erlang.higher_order.«proper_list/1» input = .ok Term.true) :
    Lynx.Shen.ApplyMapList.IsList input := by
  induction input using Lynx.Shen.termListInduct with
  | nil => exact .nil
  | cons head tail ih =>
      apply Lynx.Shen.ApplyMapList.IsList.cons
      exact ih proper
  | other value notNil notCons =>
      simp [Erlang.higher_order.«proper_list/1»] at proper

private theorem structural_is_list (value : Term)
    (isList : Lynx.Shen.ApplyMapList.IsList value) :
    Erlang.erlang.«is_list/1» value = .ok Term.true := by
  cases isList <;> rfl

/-- The abstract callback-result derivation used by the Shen certificate is
transported to the actual generated `map/2` evaluator and its sole dispatcher
table. The callback table entries are pure, so this holds at depth zero and at
every larger depth. -/
theorem generated_map_bridge (depth : Nat) (input callback : Term)
    (proper : Erlang.higher_order.«proper_list/1» input = .ok Term.true)
    (callbackAllowed :
      callback = .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∨
      callback = .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[]) :
    ∃ output,
      Lynx.Shen.ApplyMapList.MapResult fixtureCallbackReturns callback input output ∧
      fixtureMapEval depth callback input = .ok output ∧
      Erlang.erlang.«is_list/1» output = .ok Term.true := by
  obtain ⟨output, result, returned, outputIsList⟩ :=
    Lynx.Shen.ApplyMapList.MapResult.evaluator_sound
      (fixtureMapEval depth callback)
      (fixtureCallbackEval depth callback)
      fixtureCallbackReturns callback
      (by simp [fixtureMapEval, Erlang.higher_order.«map/2»])
      (by
        intro head tail
        simp [fixtureMapEval, fixtureCallbackEval, Erlang.higher_order.«map/2»])
      (by
        intro head
        rcases callbackAllowed with callback0 | callback1
        · subst callback
          refine ⟨.tuple #[head], ?_, ?_⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · simp [fixtureCallbackEval,
              Erlang.higher_order.«-map_returns_list_requires/2-fun-0-/1»]
        · subst callback
          refine ⟨head, ?_, ?_⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · simp [fixtureCallbackEval,
              Erlang.higher_order.«-map_returns_list_requires/2-fun-1-/1»])
      input (proper_list_implies_structural input proper)
  exact ⟨output, result, returned, structural_is_list output outputIsList⟩

/-- The actual translated input/requirement/expectation path. This uses the
generated requires helper to obtain the finite callback cases, the concrete
map bridge above, and the generated ensures helper through `Lynx.apply`. -/
theorem generated_fixture_law (input callback : Term)
    (precondition :
      Erlang.higher_order.«map_returns_list_requires/2» input callback = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply Erlang.higher_order.«map_returns_list_ensures/2»
        Erlang.program.fun_table depth input callback = .ok Term.true := by
  have valid :
      Erlang.higher_order.«proper_list/1» input = .ok Term.true ∧
        (callback = .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∨
          callback = .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[]) := by
    cases proper : Erlang.higher_order.«proper_list/1» input <;>
      simp [Erlang.higher_order.«map_returns_list_requires/2», proper,
        Lynx.Except.andAlso_eq] at precondition
    split at precondition <;> simp_all [Erlang.lists.«member/2»]
    by_cases first : callback =
      .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] <;> simp_all
  refine ⟨0, fun depth _ => ?_⟩
  obtain ⟨output, _, returned, isList⟩ :=
    generated_map_bridge depth input callback valid.1 valid.2
  have returned' :
      Erlang.higher_order.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
        input callback = .ok output := by
    simpa [fixtureMapEval] using returned
  simp [Lynx.apply, Erlang.higher_order.«map_returns_list_ensures/2», returned', isList]

end Erlang.higher_order.applyMapBridge

run_cmd do
  LynxTest.ProofAudit.checkModule `higher_order_apply_map_bridge
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.generated_map_bridge
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.generated_fixture_law
    #[``propext, ``Classical.choice, ``Quot.sound]
