import LynxTest.Fixtures.ShenDictionaryGenerated
import Lynx.Shen.DictionaryRoundtrip
import LynxTest.ProofAudit

namespace LynxTest.ShenDictionaryGenerated

open Lynx Lynx.Shen.DictionaryRoundtrip

theorem put_generated (dispatch : Dispatcher) (key value : Term) :
    Erlang.shen_dictionary_roundtrip.«put_get/2» dispatch key value =
      (putGet dispatch key value >>= fun result =>
        Result.ofExcept (Erlang.erlang.«=:=/2» result value)) := by
  simp [Erlang.shen_dictionary_roundtrip.«put_get/2», putGet]

theorem erase_generated (dispatch : Dispatcher) (key : Term) :
    Erlang.shen_dictionary_roundtrip.«erase_get/1» dispatch key =
      (eraseGet dispatch key >>= fun result =>
        Result.ofExcept (Erlang.erlang.«=:=/2» result (.atom "undefined"))) := by
  simp [Erlang.shen_dictionary_roundtrip.«erase_get/1», eraseGet]

private theorem observe_bind (computation : Result) (env next : Environment) (value : Term)
    (f : Term → Result) (h : observe computation env = some (value, next))
    (hf : f value = .ok Term.true) :
    observe (computation >>= f) env = some (Term.true, next) := by
  cases computation <;> simp [observe] at h ⊢
  rename_i first
  cases hfirst : first env <;> simp [hfirst] at h ⊢
  rename_i state tail
  cases tail <;> simp at h ⊢
  rename_i last
  cases hlast : last state <;> simp [hlast] at h ⊢
  rename_i actual
  cases h
  subst actual
  subst state
  simp [hf]

theorem put_actual (dispatch : Dispatcher) (env : Environment) (key value : Term) :
    observe (Erlang.shen_dictionary_roundtrip.«put_get/2» dispatch key value) env =
      some (Term.true, { env with pdict := (key, value) :: (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  rw [put_generated]
  apply observe_bind _ _ _ _ _ (put_get dispatch env key value)
  simp

theorem erase_actual (dispatch : Dispatcher) (env : Environment) (key : Term) :
    observe (Erlang.shen_dictionary_roundtrip.«erase_get/1» dispatch key) env =
      some (Term.true, { env with pdict := (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  rw [erase_generated]
  apply observe_bind _ _ _ _ _ (erase_get dispatch env key)
  simp

private def table : Term.FunTable :=
  [{ module := "shen_dictionary_roundtrip", name := "put_get", arity := 2,
     entry := .effectful fun dispatch _ args =>
       Erlang.shen_dictionary_roundtrip.«put_get/2» dispatch (args.getD 0 .nil) (args.getD 1 .nil) },
   { module := "shen_dictionary_roundtrip", name := "erase_get", arity := 1,
     entry := .effectful fun dispatch _ args =>
       Erlang.shen_dictionary_roundtrip.«erase_get/1» dispatch (args.getD 0 .nil) }]

theorem put_dispatched (depth : Nat) (env : Environment) (key value : Term) :
    observe ((Dispatcher.ofTable table (depth + 1)).call
      (.function true "shen_dictionary_roundtrip" "put_get" 2 #[]) #[key, value]) env =
      some (Term.true, { env with pdict := (key, value) :: (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  simpa [Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find, table] using
    put_actual (Dispatcher.ofTable table depth) env key value

theorem erase_dispatched (depth : Nat) (env : Environment) (key : Term) :
    observe ((Dispatcher.ofTable table (depth + 1)).call
      (.function true "shen_dictionary_roundtrip" "erase_get" 1 #[]) #[key]) env =
      some (Term.true, { env with pdict := (env.pdict.filter
        (fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)) }) := by
  simpa [Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find, table] using
    erase_actual (Dispatcher.ofTable table depth) env key

end LynxTest.ShenDictionaryGenerated

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenDictionaryGenerated
