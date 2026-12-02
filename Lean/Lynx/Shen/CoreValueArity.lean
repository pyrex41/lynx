module

public import Lynx.Term.Runner

/-! A typed model of Core's multi-value product and bind shape. `Runner.product`
emits `()` for zero values, a bare term for one, and right-associated pairs
for two or more. Bind names must match that value arity before lexical bindings
are extended. -/

namespace Lynx.Shen.CoreValueArity

open Lynx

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
