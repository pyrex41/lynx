module

public import Lynx.Shen.SymbolicDictionaryKeys

/-! A deliberately restricted model of `sr.equal Key Stored [] true`, as used
by `ss.lookup` and `ss.remove` in `Shen/shen/sequential.shen`. It covers the
first reflexive clause and integer/atom literal clauses, including the final
shape-distinct fallback for an integer versus an atom. Other inputs return
unknown: in particular this is not a model of bounded integer reasoning, PID,
float, bitstring, cons, tuple, map, or function comparison. Integer literals
here represent already-decoded canonical source integers; correspondence of
Shen's decimal strings to those integers is not claimed. The source branches
are `sr.equal` lines 585, 588, 601, and 621–622 of `runtime.shen`; mixed
integer/atom inputs do not satisfy the preceding integer-status guards. -/

namespace Lynx.Shen.KnownComparison
open Lynx Lynx.Shen.SymbolicDictionaryKeys

public inductive Value where
  | symbol : Nat → Value
  | integer : Int → Value
  | atom : String → Value
  deriving DecidableEq

@[expose] public def denote (valuation : Nat → Term) : Value → Term
  | .symbol n => valuation n
  | .integer n => .integer n
  | .atom s => .atom s

@[expose] public def compare (a b : Value) : Comparison :=
  if a = b then .yes else
    match a, b with
    | .integer _, .integer _ => .no
    | .atom _, .atom _ => .no
    | .integer _, .atom _ => .no
    | .atom _, .integer _ => .no
    | _, _ => .unknown

@[expose] public def exact (a b : Term) : Comparison :=
  if Term.equalExact (Term.fuel a b) a b then .yes else .no

public theorem stable (valuation : Nat → Term) :
    Stable (denote valuation) compare exact := by
  intro a b known
  by_cases same : a = b
  · subst b
    simp [compare, exact, Term.equalExact_eq_decide]
  · cases a <;> cases b <;>
      simp_all [compare, denote, exact, Term.equalExact_eq_decide]

public theorem lookup_substitution (valuation : Nat → Term) (undefined key : Value)
    (entries : Dictionary Value) (result : Value)
    (success : lookup compare undefined key entries = some result) :
    lookup exact (denote valuation undefined) (denote valuation key)
      (resolveDictionary (denote valuation) entries) = some (denote valuation result) :=
  lookup_stable _ _ _ (stable valuation) _ _ _ _ success

public theorem remove_substitution (valuation : Nat → Term) (key : Value)
    (entries result : Dictionary Value)
    (success : remove compare key entries = some result) :
    remove exact (denote valuation key) (resolveDictionary (denote valuation) entries) =
      some (resolveDictionary (denote valuation) result) :=
  remove_stable _ _ _ (stable valuation) _ _ _ success

end Lynx.Shen.KnownComparison
