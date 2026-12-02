module

import Lynx.Shen.ApplyMapList
import Lynx.Shen.ApplyMapListJson
public meta import LynxTest.Fixtures.HigherOrderJson
import Lean
import Erlang.higher_order
import Erlang.program
public meta import LynxTest.ProofAudit

/-! This is a test-only bridge over the generated fixture modules, which are
kept unchanged. `FixtureSourceShape` records the exact generated Lean
equations for the map clauses, requires helper, ensures helper, and the two
pure dispatcher calls. The translation integration test checks that the JSON and Lean outputs are
regenerated from the same Erlang source. The elaborator below parses the actual
JSON bytes and compares them with the captured Lean Json value. The kernel JSON
decoder checks the relevant map/callback/contract shape; this file proves the
actual generated Lean source equations and joins the checked results. The
decoder accepts only this normalized fixture slice, not alpha-renamed binders. -/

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

private def identityFunction : Term :=
  .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[]

private def wrapFunction : Term :=
  .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[]

private def fixtureFunctions : Term := .list [identityFunction, wrapFunction]

private def identityCandidate : Lynx.Shen.ClosedCallbacks.Callback :=
  ⟨false, "higher_order", "-map_returns_list_requires/2-fun-1-", 1⟩

private def wrapCandidate : Lynx.Shen.ClosedCallbacks.Callback :=
  ⟨false, "higher_order", "-map_returns_list_requires/2-fun-0-", 1⟩

private def fixtureCandidates : List Lynx.Shen.ClosedCallbacks.Callback :=
  [identityCandidate, wrapCandidate]

private def fixtureRequirement (input callback : Term) : Except Exception Term :=
  Lynx.Except.andAlso (Erlang.higher_order.«proper_list/1» input) do
    Erlang.lists.«member/2» callback fixtureFunctions

structure FixtureSourceShape where
  mapNil : ∀ depth callback,
    Erlang.higher_order.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      .nil callback = .ok .nil
  mapCons : ∀ depth callback head tail,
    Erlang.higher_order.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.cons head tail) callback = do
        let mappedHead ← (Dispatcher.ofTable Erlang.program.fun_table depth).pure callback #[head]
        let mappedTail ← Erlang.higher_order.«map/2»
          (Dispatcher.ofTable Erlang.program.fun_table depth) tail callback
        pure (.cons mappedHead mappedTail)
  requirement : ∀ input callback,
    Erlang.higher_order.«map_returns_list_requires/2» input callback =
      fixtureRequirement input callback
  expectation : ∀ depth input callback,
    Erlang.higher_order.«map_returns_list_ensures/2»
        (Dispatcher.ofTable Erlang.program.fun_table depth) input callback = do
      let mapped ← Erlang.higher_order.«map/2»
        (Dispatcher.ofTable Erlang.program.fun_table depth) input callback
      Erlang.erlang.«is_list/1» mapped
  identityPure : ∀ depth input,
    fixtureCallbackEval depth identityFunction input = .ok input
  wrapPure : ∀ depth input,
    fixtureCallbackEval depth wrapFunction input = .ok (.tuple #[input])

theorem fixtureSourceShape : FixtureSourceShape := by
  constructor
  · intro depth callback
    rfl
  · intro depth callback head tail
    rfl
  · intro input callback
    rfl
  · intro depth input callback
    rfl
  · intro depth input
    simp [fixtureCallbackEval, identityFunction,
      Erlang.higher_order.«-map_returns_list_requires/2-fun-1-/1»]
  · intro depth input
    simp [fixtureCallbackEval, wrapFunction,
      Erlang.higher_order.«-map_returns_list_requires/2-fun-0-/1»]

/-- Given acceptance of the captured input AST, its exact checked map and
contract shape is paired with the independently proved equations of the actual
generated Lean source. Fixture regeneration is the source-level bridge between
the captured JSON and generated modules. -/
theorem fixtureInputAndSourceShape
    (accepted : Lynx.Shen.ApplyMapListJson.decode LynxTest.HigherOrderJson.fixture = some ()) :
    Lynx.Shen.ApplyMapListJson.mapShape LynxTest.HigherOrderJson.fixture = true ∧
      Lynx.Shen.ApplyMapListJson.contractsShape LynxTest.HigherOrderJson.fixture = true ∧
      Lynx.Shen.ApplyMapListJson.tableShape LynxTest.HigherOrderJson.fixture = true ∧
      Lynx.Shen.ApplyMapListJson.lawShape LynxTest.HigherOrderJson.fixture = true ∧
      FixtureSourceShape := by
  obtain ⟨mapChecked, rest⟩ :=
    Lynx.Shen.ApplyMapListJson.decode_checked_shape accepted
  exact ⟨mapChecked, ⟨rest.1, ⟨rest.2.1, ⟨rest.2.2, fixtureSourceShape⟩⟩⟩⟩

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
theorem generated_map_bridge (source : FixtureSourceShape) (depth : Nat) (input callback : Term)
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
      (by simpa [fixtureMapEval] using source.mapNil depth callback)
      (by
        intro head tail
        simpa [fixtureMapEval, fixtureCallbackEval] using source.mapCons depth callback head tail)
      (by
        intro head
        rcases callbackAllowed with callback0 | callback1
        · subst callback
          refine ⟨.tuple #[head], ?_, ?_⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · simpa [wrapFunction] using source.wrapPure depth head
        · subst callback
          refine ⟨head, ?_, ?_⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · simpa [identityFunction] using source.identityPure depth head)
      input (proper_list_implies_structural input proper)
  exact ⟨output, result, returned, structural_is_list output outputIsList⟩

/-- The actual translated input/requirement/expectation path. This uses the
generated requires helper to obtain the finite callback cases, the concrete
map bridge above, and the generated ensures helper through `Lynx.apply`. -/
theorem generated_fixture_law (source : FixtureSourceShape) (input callback : Term)
    (precondition :
      Erlang.higher_order.«map_returns_list_requires/2» input callback = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply Erlang.higher_order.«map_returns_list_ensures/2»
        Erlang.program.fun_table depth input callback = .ok Term.true := by
  have valid :
      Erlang.higher_order.«proper_list/1» input = .ok Term.true ∧
        (callback = .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∨
          callback = .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[]) := by
    rw [source.requirement input callback] at precondition
    cases proper : Erlang.higher_order.«proper_list/1» input <;>
      simp [fixtureRequirement, proper,
        Lynx.Except.andAlso_eq] at precondition
    split at precondition <;> simp_all
    have callbackCases :
        callback = .function false "higher_order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∨
          callback = .function false "higher_order" "-map_returns_list_requires/2-fun-1-" 1 #[] := by
      have member :
          Erlang.lists.«member/2» callback
            (Term.list (fixtureCandidates.map Lynx.Shen.ClosedCallbacks.Callback.term)) =
            .ok Term.true := by
        simpa [fixtureFunctions, fixtureCandidates, identityCandidate, wrapCandidate,
          identityFunction, wrapFunction, Lynx.Shen.ClosedCallbacks.Callback.term] using precondition
      apply Lynx.Shen.ClosedCallbacks.cases_sound callback fixtureCandidates member
      intro candidate included
      simp only [fixtureCandidates, List.mem_cons, List.not_mem_nil, or_false] at included
      rcases included with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact callbackCases
  refine ⟨0, fun depth _ => ?_⟩
  obtain ⟨output, _, returned, isList⟩ :=
    generated_map_bridge source depth input callback valid.1 valid.2
  have returned' :
      Erlang.higher_order.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
        input callback = .ok output := by
    simpa [fixtureMapEval] using returned
  rw [Lynx.apply_eq, source.expectation depth input callback]
  simp [returned', isList]

/-- The checked JSON source shape composes with the actual generated Lean
shape before proving the original law. -/
theorem generated_fixture_law_from_input (input callback : Term)
    (accepted : Lynx.Shen.ApplyMapListJson.decode LynxTest.HigherOrderJson.fixture = some ())
    (precondition :
      Erlang.higher_order.«map_returns_list_requires/2» input callback = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply Erlang.higher_order.«map_returns_list_ensures/2»
        Erlang.program.fun_table depth input callback = .ok Term.true := by
  obtain ⟨_, rest⟩ := fixtureInputAndSourceShape accepted
  exact generated_fixture_law rest.2.2.2 input callback precondition

end Erlang.higher_order.applyMapBridge

run_cmd do
  let bytes ← IO.FS.readFile "test/fixtures/translations/higher_order.json"
  let parsed ← match Lean.Json.parse bytes with
    | .ok value => pure value
    | .error message => throwError s!"invalid higher_order.json: {message}"
  unless parsed == LynxTest.HigherOrderJson.fixture do
    throwError "captured HigherOrderJson.fixture differs from higher_order.json"
  LynxTest.ProofAudit.checkModule `higher_order_apply_map_bridge
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.generated_map_bridge
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.generated_fixture_law
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.fixtureInputAndSourceShape
    #[``propext, ``Classical.choice, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration
    ``Erlang.higher_order.applyMapBridge.generated_fixture_law_from_input
    #[``propext, ``Classical.choice, ``Quot.sound]
