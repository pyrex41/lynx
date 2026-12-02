module

public import Lynx.Shen.ClosedCallbacks
public import Lynx.Shen.Reference

/-! A small source-shape contract for the translated `higher_order` fixture.

The Shen checker accepts `apply-map-list` only for this shape: a pure map
function that dispatches through the sole program function table, a
`proper_list(Input) andalso lists:member(Callback, Functions)` requirement,
and an ensure helper that checks `is_list(map(Input, Callback))`. This module
formalizes the finite-case transport and list-induction argument abstractly;
it does not parse JSON or prove that the Shen source matcher validates the
Lean definitions in the translated fixture. The concrete source/evaluator
bridge is the generated `Erlang.higher_order.laws.map_returns_list/2` proof,
which unfolds `map/2`, dispatches through `Erlang.program.fun_table`, and
checks the actual `is_list/1` result. The missing formal connection is a
checked Lean witness that the Shen matcher’s accepted JSON/table shape maps to
those generated Lean definitions. -/

namespace Lynx.Shen.ApplyMapList

open Lynx

abbrev Callback := Lynx.Shen.ClosedCallbacks.Callback

private inductive MapBodyShape where
  | nilAndConsRecursive
  | consCallsCallbackThenTailMap
  deriving DecidableEq

private inductive RequirementShape where
  | properListAndMember
  deriving DecidableEq

private inductive ExpectationShape where
  | mapThenIsList
  deriving DecidableEq

private structure DispatcherShape where
  moduleName : String
  tableName : String
  tableCount : Nat
  callbacks : List Callback
  entriesPure : Bool
  entriesDoNotDispatch : Bool
  applyDepth : Nat
  deriving DecidableEq

/-- The exact module/helper/table metadata required by the accepted rule.
The body-shape tags stand for the source clauses checked by the Shen matcher. -/
private structure SourceShape where
  moduleName : String
  mapName : String
  requiresName : String
  ensuresName : String
  mapPurity : String
  mapDispatches : Bool
  requiresDispatches : Bool
  ensuresDispatches : Bool
  bodyShape : MapBodyShape
  requirementShape : RequirementShape
  expectationShape : ExpectationShape
  callbacks : List Callback
  dispatcher : DispatcherShape
  deriving DecidableEq

private def identityCallback : Callback :=
  ⟨false, "higher_order", "-map_returns_list_requires/2-fun-1-", 1⟩

private def wrapCallback : Callback :=
  ⟨false, "higher_order", "-map_returns_list_requires/2-fun-0-", 1⟩

private def fixtureCallbacks : List Callback := [identityCallback, wrapCallback]

private def fixtureSource : SourceShape :=
  { moduleName := "Erlang.higher_order"
    mapName := "map"
    requiresName := "map_returns_list_requires"
    ensuresName := "map_returns_list_ensures"
    mapPurity := "pure"
    mapDispatches := true
    requiresDispatches := false
    ensuresDispatches := true
    bodyShape := .nilAndConsRecursive
    requirementShape := .properListAndMember
    expectationShape := .mapThenIsList
    callbacks := fixtureCallbacks
    dispatcher :=
      { moduleName := "Erlang.program"
        tableName := "fun_table"
        tableCount := 1
        callbacks := fixtureCallbacks
        entriesPure := true
        entriesDoNotDispatch := true
        applyDepth := 0 } }

/-- The primitive source metadata checks corresponding to `sk.apply-map-list`.
The callback list and dispatch table are the exact finite set used in the
original translated fixture. -/
private def SourceShape.valid (source : SourceShape) : Prop :=
  source.moduleName = "Erlang.higher_order" ∧
  source.mapName = "map" ∧
  source.requiresName = "map_returns_list_requires" ∧
  source.ensuresName = "map_returns_list_ensures" ∧
  source.mapPurity = "pure" ∧
  source.mapDispatches = true ∧
  source.requiresDispatches = false ∧
  source.ensuresDispatches = true ∧
  source.bodyShape = .nilAndConsRecursive ∧
  source.requirementShape = .properListAndMember ∧
  source.expectationShape = .mapThenIsList ∧
  source.callbacks = fixtureCallbacks ∧
  source.dispatcher.moduleName = "Erlang.program" ∧
  source.dispatcher.tableName = "fun_table" ∧
  source.dispatcher.tableCount = 1 ∧
  source.dispatcher.callbacks = source.callbacks ∧
  source.dispatcher.entriesPure = true ∧
  source.dispatcher.entriesDoNotDispatch = true ∧
  source.dispatcher.applyDepth = 0

private theorem fixtureSource_valid : fixtureSource.valid := by
  unfold SourceShape.valid
  repeat' first | rfl | constructor

/-- The same structural list domain as Erlang's `is_list/1`. -/
public inductive IsList : Term → Prop where
  | nil : IsList .nil
  | cons : IsList tail → IsList (.cons head tail)

/-- The map clause equations and callback evaluator facts validated for the
source-shaped map body. A `MapResult` is a successful map return, not a
blocked evaluation. -/
public inductive MapResult (callbackReturns : Term → Term → Term → Prop)
    (callback : Term) : Term → Term → Prop where
  | nil : MapResult callbackReturns callback .nil .nil
  | cons {head tail mappedHead mappedTail} :
      callbackReturns callback head mappedHead →
      MapResult callbackReturns callback tail mappedTail →
      MapResult callbackReturns callback (.cons head tail) (.cons mappedHead mappedTail)

public def CallbackReturns (callback input output : Term) : Prop :=
  (callback = identityCallback.term ∧ output = input) ∨
  (callback = wrapCallback.term ∧ output = .tuple #[input])

private theorem fixtureCallbacks_succeed :
    ∀ candidate ∈ fixtureCallbacks, ∀ input,
      ∃ output, CallbackReturns candidate.term input output := by
  intro candidate included input
  simp only [fixtureCallbacks, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl
  · exact ⟨input, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.tuple #[input], Or.inr ⟨rfl, rfl⟩⟩

public def OriginalRequires (callback input : Term) : Prop :=
  IsList input ∧
    Erlang.lists.«member/2» callback
      (Term.list (fixtureCallbacks.map Lynx.Shen.ClosedCallbacks.Callback.term)) =
      .ok Term.true

public def OriginalExpectation (callback input : Term) : Prop :=
  ∃ output, MapResult CallbackReturns callback input output ∧ IsList output

/-- Source-shape validation covers both the original helper metadata and the
sole pure, non-dispatching `Erlang.program.fun_table` selected by apply. -/
private theorem fixture_source_shape_valid : fixtureSource.valid := fixtureSource_valid

/-- Constructive finite-case/list-induction transport for the fixture's
quantified map law. `MapResult` abstracts the successful return equations
validated by the accepted body shape; this theorem does not itself connect
those equations to the generated `«map/2»` evaluator (see the module note). -/
public theorem originalLaw_sound (callback input : Term)
    (requires : OriginalRequires callback input) :
    OriginalExpectation callback input := by
  rcases requires with ⟨inputIsList, member⟩
  have callbackSucceeds : ∀ head, ∃ output, CallbackReturns callback head output := by
    apply Lynx.Shen.ClosedCallbacks.cases_sound callback fixtureCallbacks member
    exact fixtureCallbacks_succeed
  have mapSucceeds : ∀ value, IsList value →
      ∃ output, MapResult CallbackReturns callback value output ∧ IsList output := by
    intro value
    induction value using Lynx.Shen.termListInduct with
    | nil =>
        intro _
        exact ⟨.nil, .nil, .nil⟩
    | cons head tail ih =>
        intro proper
        cases proper with
        | cons tailProper =>
            obtain ⟨mappedTail, tailMaps, tailIsList⟩ := ih tailProper
            obtain ⟨mappedHead, headMaps⟩ := callbackSucceeds head
            exact ⟨.cons mappedHead mappedTail, .cons headMaps tailMaps, .cons tailIsList⟩
    | other value notNil notCons =>
        intro proper
        cases proper with
        | nil => exact False.elim (notNil rfl)
        | cons _ => exact False.elim (notCons _ _ rfl)
  exact mapSucceeds input inputIsList

end Lynx.Shen.ApplyMapList
