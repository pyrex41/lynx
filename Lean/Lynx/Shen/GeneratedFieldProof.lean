module

public import Lynx.Shen.GeneratedFieldEval

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

set_option linter.unusedSimpArgs false

@[expose] public def fieldEntryEncoding (entry : String × SValue) : SValue :=
  .list [.string entry.1, entry.2]

@[expose] public def fieldObjectEncoding (entries : List (String × SValue)) : SValue :=
  .list [.symbol "jo", .list (entries.map fieldEntryEncoding)]

@[expose] public def fieldLookup (key : String) : List (String × SValue) → Option SValue
  | [] => none
  | (name, value) :: rest => if key = name then some value else fieldLookup key rest

@[expose] public def lookupEncoding : Option SValue → SValue
  | none => .symbol "missing"
  | some value => value

public theorem getList_nil (fuel : Nat) (key : String) :
    callField (fuel + 2) "sd.get-list" [.string key, .list []] = some (.symbol "missing") := by
  simp [callField, fieldProcedures, entriesProcedure, getListProcedure, chooseFieldClause,
    matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField, lookup, evalField]

public theorem getList_head (fuel : Nat) (key : String) (value : SValue) (rest : List SValue) :
    callField (fuel + 5) "sd.get-list" [.string key,
      .list (.list [.string key, value] :: rest)] = some value := by
  simp [callField, fieldProcedures, entriesProcedure, getListProcedure, chooseFieldClause,
    matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField, lookup, sameFieldKey, evalField]

public theorem getList_skip (fuel : Nat) (key other : String) (value : SValue)
    (rest : List SValue) (different : key ≠ other) :
    callField (fuel + 8) "sd.get-list" [.string key,
      .list (.list [.string other, value] :: rest)] = callField (fuel + 6) "sd.get-list" [.string key, .list rest] := by
  conv =>
    lhs
    unfold callField
    simp [fieldProcedures, entriesProcedure, getListProcedure, chooseFieldClause,
      matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField, lookup, sameFieldKey, evalField, different]

/-- Recursive source lookup returns the first matching value and preserves
first-match behavior for duplicate keys. -/
public theorem getList_exact (key : String) (entries : List (String × SValue)) (slack : Nat) :
    callField (2 * entries.length + slack + 8) "sd.get-list"
      [.string key, .list (entries.map fieldEntryEncoding)] = some (lookupEncoding (fieldLookup key entries)) := by
  induction entries with
  | nil => simpa [fieldLookup, lookupEncoding] using getList_nil (slack + 6) key
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, fieldEntryEncoding]
    by_cases equal : key = name
    · subst name
      rw [show 2 * rest.length + 2 + slack + 8 = (2 * rest.length + slack + 5) + 5 by omega]
      simpa [fieldLookup, lookupEncoding] using getList_head (2 * rest.length + slack + 5) key value (rest.map fieldEntryEncoding)
    · rw [show 2 * rest.length + 2 + slack + 8 = (2 * rest.length + slack + 2) + 8 by omega]
      rw [getList_skip (2 * rest.length + slack + 2) key name value (rest.map fieldEntryEncoding) equal]
      rw [show 2 * rest.length + slack + 2 + 6 = 2 * rest.length + slack + 8 by omega]
      simpa [fieldLookup, equal] using ih

public theorem get_calls_entries (fuel : Nat) (key : String) (object : SValue) :
    callField (fuel + 10) "sd.get" [object, .string key] =
      (callField (fuel + 7) "sd.entries" [object]).bind
        (fun entries => callField (fuel + 8) "sd.get-list" [.string key, entries]) := by
  conv =>
    lhs
    unfold callField
    simp [fieldProcedures, entriesProcedure, getListProcedure, getProcedure, chooseFieldClause,
      matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField, lookup, evalField]
  cases callField (fuel + 7) "sd.entries" [object] <;> rfl
public theorem entries_exact (fuel : Nat) (entries : List (String × SValue)) :
    callField (fuel + 2) "sd.entries" [fieldObjectEncoding entries] =
      some (.list (entries.map fieldEntryEncoding)) := by
  simp [callField, fieldProcedures, entriesProcedure, chooseFieldClause, matchFieldArgs,
    matchField, matchFieldList, bindField, lookup, evalField, fieldObjectEncoding]

/-- For any well-shaped object and string key, the loaded `sd.get` body
agrees with first-match typed lookup. -/
public theorem get_source_exact (key : String) (entries : List (String × SValue)) (slack : Nat) :
    runFieldSource (2 * entries.length + slack + 10) "sd.get" [fieldObjectEncoding entries, .string key] =
      some (lookupEncoding (fieldLookup key entries)) := by
  rw [field_source_run, get_calls_entries]
  have h : callField (2 * entries.length + slack + 7) "sd.entries" [fieldObjectEncoding entries] =
      some (.list (entries.map fieldEntryEncoding)) := by
    simpa [Nat.add_assoc] using entries_exact (2 * entries.length + slack + 5) entries
  rw [h]
  simp only [Option.bind_some]
  exact getList_exact key entries slack

end Lynx.Shen.GeneratedShenSyntax
