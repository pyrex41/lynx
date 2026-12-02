module

public import Lynx.Modules.Erlang.erlang.Process
public import Lynx.Shen.MapPermutation

namespace Lynx.Shen.DictionaryOrders

open Erlang.erlang

/-- Elements observed by the enumeration operations. Order is handled
separately by the permutation search. -/
public inductive Projection where
  | entries
  | keys
  | keysMatching (value : Term)

@[expose] public def project : Projection → List (Term × Term) → List Term
  | .entries, dictionary => dictionary.map fun (key, value) => .tuple #[key, value]
  | .keys, dictionary => dictionary.map Prod.fst
  | .keysMatching value, dictionary => dictionary.filterMap fun (key, stored) =>
      if Term.equalExact (Term.fuel value stored) value stored then some key else none

@[expose] public def encode (values : List Term) : Term := values.foldr Term.cons Term.nil

public theorem get_entries (dispatch : Dispatcher) (env : Environment) :
    («get/0» dispatch).run env [] = (.ok (encode (project .entries env.pdict)), env) := by
  change (Result.get (fun env => .ok (encode (project .entries env.pdict)))).run env [] = _
  simp

public theorem get_keys (dispatch : Dispatcher) (env : Environment) :
    («get_keys/0» dispatch).run env [] = (.ok (encode (project .keys env.pdict)), env) := by
  change (Result.get (fun env => .ok (encode (project .keys env.pdict)))).run env [] = _
  simp

public theorem get_matching_keys (dispatch : Dispatcher) (env : Environment) (value : Term) :
    («get_keys/1» dispatch value).run env [] =
      (.ok (encode (project (.keysMatching value) env.pdict)), env) := by
  change (Result.get (fun env => .ok (encode (project (.keysMatching value) env.pdict)))).run env [] = _
  simp

public theorem erase_entries (dispatch : Dispatcher) (env : Environment) :
    («erase/0» dispatch).run env [] =
      (.ok (encode (project .entries env.pdict)), { env with pdict := [] }) := by
  change (Result.get (fun env => .set { env with pdict := [] }
    (.ok (encode (project .entries env.pdict))))).run env [] = _
  simp

/-- The projection check covers any order of the observed elements. For an
erase operation every such result accompanies the same cleared dictionary. -/
public theorem all_projection_orders (projection : Projection) (env : Environment)
    (check : Term → Bool) (order : List Term)
    (ordering : (project projection env.pdict).Perm order)
    (checked : (MapPermutation.permutations (project projection env.pdict)).all
      (fun values => check (encode values)) = true) : check (encode order) = true :=
  MapPermutation.all_sound checked ordering

end Lynx.Shen.DictionaryOrders
