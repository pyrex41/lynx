module

public import Lynx.Modules.Erlang.erlang.Process

namespace Lynx.Shen.DictionaryRoundtrip

open Erlang.erlang

/-- Denotation of the two accepted straight-line dictionary shapes. -/
@[expose] public def putGet (dispatch : Dispatcher) (key value : Term) : Result :=
  «put/2» dispatch key value >>= fun _ => «get/1» dispatch key

@[expose] public def eraseGet (dispatch : Dispatcher) (key : Term) : Result :=
  «erase/1» dispatch key >>= fun _ => «get/1» dispatch key

/-- Observe exactly the get/set/get/return protocol of these two shapes. -/
@[expose] public def observe (computation : Result) (env : Environment) :
    Option (Term × Environment) :=
  match computation with
  | .get first =>
    match first env with
    | .set next (.get last) =>
      match last next with
      | .ok value => some (value, next)
      | _ => none
    | _ => none
  | _ => none

public theorem put_get (dispatch : Dispatcher) (env : Environment) (key value : Term) :
    observe (putGet dispatch key value) env =
      some (value, { env with pdict := (key, value) :: (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  simp [observe, putGet, «put/2», «get/1», get, getThe, MonadStateOf.get, set]

private theorem find_filtered (key : Term) (entries : List (Term × Term)) :
    (entries.filter (fun entry => !decide (Term.compareExact (Term.fuel key entry.1) key entry.1 = .eq))).findSome?
      (fun entry =>
        if Term.compareExact (Term.fuel key entry.1) key entry.1 = .eq then some entry.2 else none) = none := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨stored, value⟩ := pair
    by_cases h : Term.compareExact (Term.fuel key stored) key stored = .eq <;> simp [h, ih]

public theorem erase_get (dispatch : Dispatcher) (env : Environment) (key : Term) :
    observe (eraseGet dispatch key) env =
      some (.atom "undefined", { env with pdict := (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  simp [observe, eraseGet, «erase/1», «get/1», get, getThe, MonadStateOf.get, set]
  rw [find_filtered]
  rfl

end Lynx.Shen.DictionaryRoundtrip
