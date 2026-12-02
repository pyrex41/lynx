module

public import Lynx.Term.Runner

/-! A typed model of Core's multi-value product and bind shape. `Runner.product`
emits `()` for zero values, a bare term for one, and right-associated pairs
for two or more. Bind names must match that value arity before lexical bindings
are extended. -/

namespace Lynx.Shen.CoreValueArity

open Lynx

/-! This is the local arity bridge for the checked Shen implementation:
`Shen/shen/control.shen` clauses `sc.comp-kind!` (`bind`, `return`),
`sc.result-binders`, and `sc.result-width!`; and
`Shen/shen/runtime.shen` clauses `sc.eval-return`, `sc.bind-results`,
`sr.bind-value`, and `sr.after-bind`. The proof covers this return-to-bind
handoff for ordinary terms. Recursive validation of every computation kind
and raw exception-token behavior remain separate obligations. -/

/-- A Core bind slot is either a variable (`some name`) or a wildcard.
The source checker counts both slots for result arity, while only variable
slots extend the lexical environment. -/
@[expose] public def CoreBinder := Option String

/-- The concrete result tag emitted by `sc.eval-return` in Shen. -/
public inductive ShenReturn where
  | one (value : Term)
  | many (values : List Term)

/-- Match `sc.eval-return`: one value uses `[ok Value]`; zero or multiple
values use `[values Values]`. -/
@[expose] public noncomputable def evalReturn : List Term → ShenReturn
  | [value] => .one value
  | values => .many values

/-- Names contributed by non-wildcard slots, preserving source order. -/
@[expose] public def coreNames : List CoreBinder → List String
  | [] => []
  | none :: rest => coreNames rest
  | some name :: rest => name :: coreNames rest

/-- The conditions validated for a Core `bind`: width counts raw slots,
including wildcards, and the named variable slots are unique. -/
@[expose] public def validCoreBinders (binders : List CoreBinder)
    (values : List Term) : Prop :=
  binders.length = values.length ∧ (coreNames binders).Nodup

/-- Follow `sc.bind-results` and `sr.bind-value`: pair slots with values in
source order, discard wildcard values, and cons each variable binding onto
the environment. Thus the final list is reverse insertion order; names are
unique, so source lookup has no shadowing ambiguity within the new group. -/
@[expose] public def bindCore : List CoreBinder → List Term →
    List (String × Term) → List (String × Term)
  | [], _, env => env
  | _, [], env => env
  | none :: binders, _ :: values, env => bindCore binders values env
  | some name :: binders, value :: values, env =>
      bindCore binders values ((name, value) :: env)

/-- The validation and environment update performed by the source bind
checker/evaluator pair. -/
@[expose] public def bindCoreChecked (binders : List CoreBinder)
    (values : List Term) (env : List (String × Term)) :
    Option (List (String × Term)) :=
  if _valid : binders.length = values.length then
    if _unique : (coreNames binders).Nodup then
      some (bindCore binders values env)
    else none
  else none

/-- Consume the two result forms recognized by `sr.after-bind`. Both forms
ultimately pass their complete value vector to `sc.bind-results`. -/
@[expose] public noncomputable def afterReturnBind (binders : List CoreBinder)
    (values : List Term) (env : List (String × Term)) :
    Option (List (String × Term)) :=
  match evalReturn values with
  | .one value => bindCoreChecked binders [value] env
  | .many returned => bindCoreChecked binders returned env

/-- The return tags are a representation choice only: `sr.after-bind` sees
the original value vector in either the singleton or plural branch. -/
public theorem afterReturnBind_agrees (binders : List CoreBinder)
    (values : List Term) (env : List (String × Term)) :
    afterReturnBind binders values env = bindCoreChecked binders values env := by
  cases values with
  | nil => rfl
  | cons value rest => cases rest with
    | nil => rfl
    | cons next more => rfl

/-- A return accepted at the bind's checked width passes exactly that many
values to the matching variable/wildcard slots. -/
public theorem checkedReturnAgreesWithBind
    (binders : List CoreBinder) (values : List Term)
    (widthValid : values.length = binders.length)
    (unique : (coreNames binders).Nodup) (env : List (String × Term)) :
    bindCoreChecked binders values env = some (bindCore binders values env) := by
  unfold bindCoreChecked
  simp [widthValid, unique]

/-- The Lean type produced by the Core decoder's `product` helper. -/
@[expose] public def Packed : List Term → Type
  | [] => Unit
  | [_] => Term
  | _ :: second :: rest => Term × Packed (second :: rest)

/-- Pack values in the exact zero/singleton/right-associated shape used by
`Lean.Runner` when it translates a Core `return`. -/
@[expose] public noncomputable def pack : (values : List Term) → Packed values
  | [] => ()
  | [value] => value
  | first :: second :: rest => (first, pack (second :: rest))

/-- Recover the ordered values from a packed Core result. -/
@[expose] public noncomputable def unpack : (values : List Term) → Packed values → List Term
  | [], _ => []
  | [_], value => [value]
  | _ :: second :: rest, (first, more) => first :: unpack (second :: rest) more

/-- The packed representation preserves every Core value and its position. -/
public theorem unpack_pack (values : List Term) :
    unpack values (pack values) = values := by
  induction values with
  | nil => rfl
  | cons first rest induction =>
    cases rest with
    | nil => rfl
    | cons second rest => simp [pack, unpack, induction]

/-- Add one lexical binding per returned Core value. New bindings are nearest
the front of the environment, so they shadow older names. -/
@[expose] public noncomputable def bindProduct (names : List String) (values : List Term)
    (_arity : names.length = values.length) (packed : Packed values)
    (env : List (String × Term)) : List (String × Term) :=
  names.zip (unpack values packed) ++ env

/-- Validate the dynamic Core arity before packing and binding. A mismatch is
rejected without changing the lexical environment. -/
@[expose] public noncomputable def bindChecked (names : List String) (values : List Term)
    (env : List (String × Term)) : Option (List (String × Term)) :=
  if _arity : names.length = values.length then
    some (bindProduct names values _arity (pack values) env)
  else none

/-- The monadic form of a Core bind: a successful result extends lexical
bindings, while the Result runner threads process `Environment` independently. -/
@[expose] public noncomputable def bindResult (names : List String) (values : List Term)
    (arity : names.length = values.length) (env : List (String × Term))
    (computation : Result (Packed values)) (next : List (String × Term) → Result α) : Result α :=
  computation >>= fun packed => next (bindProduct names values arity packed env)

end Lynx.Shen.CoreValueArity
