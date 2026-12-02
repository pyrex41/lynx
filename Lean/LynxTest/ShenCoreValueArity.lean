module

import Lynx.Shen.CoreValueArity
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Runner
meta import LynxTest.ProofAudit

/-! The interpreter assumption is that each Core computation has a Lean return
type determined by the number of Core values, exactly as `Runner.product`
constructs it. A `let` binder therefore type-checks only when its product shape
matches that result. The checked list adapter below makes this arity boundary
explicit and rejects mismatches before binding. -/

namespace LynxTest.ShenCoreValueArity

open Lynx Lynx.Shen.CoreValueArity

private def first : Term := .atom "first"
private def second : Term := .atom "second"
private def third : Term := .atom "third"

theorem zero_values_pack_as_unit : pack [] = () := by
  rfl

theorem multiple_values_are_right_associated :
    pack [first, second, third] = (first, (second, third)) := by
  rfl

theorem zero_binders_preserve_lexical_environment :
    bindChecked [] [] [("outer", first)] = some [("outer", first)] := by
  rfl

theorem arity_mismatch_is_rejected :
    bindChecked ["only"] [first, second] [("outer", third)] = none := by
  rfl

theorem multiple_values_bind_in_order :
    bindChecked ["x", "y", "z"] [first, second, third] [] =
      some [("x", first), ("y", second), ("z", third)] := by
  rfl

theorem new_binding_shadows_outer_binding :
    bindChecked ["x"] [second] [("x", first)] =
      some [("x", second), ("x", first)] := by
  rfl

private def coreSlots : List CoreBinder := [some "x", none, some "z"]

theorem source_return_tags_match_shen_clauses :
    evalReturn [] = .many [] ∧
    evalReturn [first] = .one first ∧
    evalReturn [first, second] = .many [first, second] := by
  exact ⟨rfl, rfl, rfl⟩

/-- The wildcard consumes the middle value for arity, but creates no binding;
the Shen recursive binder loop conses later bindings ahead of earlier ones. -/
theorem source_bind_handles_positional_wildcard :
    bindCoreChecked coreSlots [first, second, third] [("outer", second)] =
      some [("z", third), ("x", first), ("outer", second)] := by
  rfl

theorem source_bind_counts_wildcards_in_arity :
    bindCoreChecked coreSlots [first, third] [] = none := by
  rfl

theorem source_bind_rejects_duplicate_names :
    bindCoreChecked [some "x", some "x"] [first, second] [] = none := by
  rfl

theorem source_after_bind_preserves_result_vector :
    afterReturnBind coreSlots [first, second, third] [] =
      bindCoreChecked coreSlots [first, second, third] [] :=
  afterReturnBind_agrees coreSlots [first, second, third] []

private def key : Term := .atom "arity_runner_state"
private def names : List String := ["x", "y"]
private def values : List Term := [first, second]
private def updated : Environment := { pdict := [(key, .atom "before")], refCounter := 2 }

private def lookup (name : String) : List (String × Term) → Option Term
  | [] => none
  | (bound, value) :: rest => if name == bound then some value else lookup name rest

/-- A set before the bind is visible in the continuation, while the two Core
values bind in source order. -/
private noncomputable def statefulBind : Result Term :=
  bindResult names values (by decide) []
    (.set updated (.ok (pack values))) fun bindings =>
      .get fun current =>
        .ok (.tuple #[
          (lookup "x" bindings).getD .nil,
          (lookup "y" bindings).getD .nil,
          ((current.pdict.head?).map Prod.snd).getD .nil])

theorem multiple_value_bind_preserves_sequential_state :
    statefulBind.run {} [] =
      (.ok (.tuple #[first, second, .atom "before"]), updated) := by
  rfl

end LynxTest.ShenCoreValueArity


run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.CoreValueArity
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.CoreValueArity.unpack_pack
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.CoreValueArity.afterReturnBind_agrees
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.CoreValueArity.checkedReturnAgreesWithBind
