module

public import Lynx.Shen.GeneratedFieldProof

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

@[expose] public def keysOkBody : Syntax :=
  match keysOkProcedure.clauses with | _ :: clause :: _ => clause.body | _ => .wildcard

@[expose] public def stringListEncoding (values : List String) : List SValue := values.map SValue.string

@[expose] public def containsFieldKey (key : String) (values : List String) : Bool :=
  values.any (fun value => key == value)

public theorem fieldMember_strings (key : String) (values : List String) :
    fieldMember (.string key) (stringListEncoding values) = containsFieldKey key values := by
  simp [fieldMember, stringListEncoding, containsFieldKey, List.any_map, Function.comp_def, sameFieldKey]

/-- The source's ordered membership/duplicate predicate over string keys. -/
@[expose] public def validFieldKeys (allowed : List String) : List String → List (String × SValue) → Bool
  | _, [] => true
  | seen, (name, _) :: rest =>
    if containsFieldKey name allowed && !(containsFieldKey name seen) then
      validFieldKeys allowed (name :: seen) rest
    else false

public theorem keysOk_nil (fuel : Nat) (allowed seen : List SValue) :
    callField (fuel + 2) "sd.keys-ok" [.list [], .list allowed, .list seen] = some (.symbol "true") := by
  simp [callField, fieldProcedures, entriesProcedure, getListProcedure, getProcedure, keysOkProcedure,
    chooseFieldClause, matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField, lookup, evalField]

/-- Separating clause matching from body evaluation avoids expanding the
nested short-circuit tree while matching arbitrary payload values. -/
public theorem keysOk_body (fuel : Nat) (name : String) (value : SValue) (rest allowed seen : List SValue) :
    callField (fuel + 12) "sd.keys-ok" [.list (.list [.string name, value] :: rest), .list allowed, .list seen] =
      evalField (fuel + 11) keysOkBody [("Seen", .list seen), ("Allowed", .list allowed),
        ("More", .list rest), ("Key", .string name)] := by rfl

public theorem keysOk_body_continue (fuel : Nat) (name : String) (rest allowed seen : List SValue)
    (member : fieldMember (.string name) allowed = true) (fresh : fieldMember (.string name) seen = false) :
    evalField (fuel + 11) keysOkBody [("Seen", .list seen), ("Allowed", .list allowed),
        ("More", .list rest), ("Key", .string name)] =
      callField (fuel + 7) "sd.keys-ok" [.list rest, .list allowed, .list (.string name :: seen)] := by
  simp [keysOkBody, keysOkProcedure, evalField, lookup, boolValue, member, fresh]

public theorem keysOk_body_not_allowed (fuel : Nat) (name : String) (rest allowed seen : List SValue)
    (member : fieldMember (.string name) allowed = false) :
    evalField (fuel + 11) keysOkBody [("Seen", .list seen), ("Allowed", .list allowed),
        ("More", .list rest), ("Key", .string name)] = some (.symbol "false") := by
  simp [keysOkBody, keysOkProcedure, evalField, lookup, boolValue, member]

public theorem keysOk_body_duplicate (fuel : Nat) (name : String) (rest allowed seen : List SValue)
    (member : fieldMember (.string name) allowed = true) (duplicate : fieldMember (.string name) seen = true) :
    evalField (fuel + 11) keysOkBody [("Seen", .list seen), ("Allowed", .list allowed),
        ("More", .list rest), ("Key", .string name)] = some (.symbol "false") := by
  simp [keysOkBody, keysOkProcedure, evalField, lookup, boolValue, member, duplicate]

/-- For arbitrary string-key entry lists, the actual recursive source body
accepts exactly allowed keys with no duplicates, retaining input order. -/
public theorem keysOk_exact (allowed seen : List String) (entries : List (String × SValue)) (slack : Nat) :
    callField (5 * entries.length + slack + 12) "sd.keys-ok"
      [.list (entries.map fieldEntryEncoding), .list (stringListEncoding allowed), .list (stringListEncoding seen)] =
      some (boolValue (validFieldKeys allowed seen entries)) := by
  induction entries generalizing seen with
  | nil => simpa [validFieldKeys, boolValue] using
      keysOk_nil (slack + 10) (stringListEncoding allowed) (stringListEncoding seen)
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, fieldEntryEncoding]
    rw [show 5 * rest.length + 5 + slack + 12 = (5 * rest.length + slack + 5) + 12 by omega]
    rw [keysOk_body]
    by_cases member : containsFieldKey name allowed = true
    · have hm : fieldMember (.string name) (stringListEncoding allowed) = true := by
        simpa [fieldMember_strings] using member
      by_cases fresh : containsFieldKey name seen = false
      · have hf : fieldMember (.string name) (stringListEncoding seen) = false := by
          simpa [fieldMember_strings] using fresh
        rw [keysOk_body_continue _ _ _ _ _ hm hf]
        rw [show 5 * rest.length + slack + 5 + 7 = 5 * rest.length + slack + 12 by omega]
        simpa [validFieldKeys, member, fresh, stringListEncoding] using ih (name :: seen)
      · have duplicate : containsFieldKey name seen = true := by
          cases h : containsFieldKey name seen <;> simp_all
        have hd : fieldMember (.string name) (stringListEncoding seen) = true := by
          simpa [fieldMember_strings] using duplicate
        rw [keysOk_body_duplicate _ _ _ _ _ hm hd]
        simp [validFieldKeys, member, duplicate, boolValue]
    · have missing : containsFieldKey name allowed = false := Bool.eq_false_iff.mpr member
      have hm : fieldMember (.string name) (stringListEncoding allowed) = false := by
        simpa [fieldMember_strings] using missing
      rw [keysOk_body_not_allowed _ _ _ _ _ hm]
      simp [validFieldKeys, missing, boolValue]

public theorem fields_calls_keys (fuel : Nat) (entries : List (String × SValue)) (allowed : List String) :
    callField (fuel + 8) "sd.fields?" [fieldObjectEncoding entries, .list (stringListEncoding allowed)] =
      callField (fuel + 6) "sd.keys-ok" [.list (entries.map fieldEntryEncoding), .list (stringListEncoding allowed), .list []] := by
  conv =>
    lhs
    unfold callField
    simp [fieldProcedures, entriesProcedure, getListProcedure, getProcedure, keysOkProcedure, fieldsProcedure,
      chooseFieldClause, matchFieldArgs, matchField, matchFieldList, matchFieldPrefix, bindField,
      lookup, evalField, fieldObjectEncoding]

/-- The loaded `sd.fields?` source exactly checks allowed membership and
uniqueness for every well-shaped object with string keys. -/
public theorem fields_source_exact (allowed : List String) (entries : List (String × SValue)) (slack : Nat) :
    runFieldSource (5 * entries.length + slack + 14) "sd.fields?"
      [fieldObjectEncoding entries, .list (stringListEncoding allowed)] =
      some (boolValue (validFieldKeys allowed [] entries)) := by
  rw [field_source_run]
  rw [show 5 * entries.length + slack + 14 = (5 * entries.length + slack + 6) + 8 by omega]
  rw [fields_calls_keys]
  simpa [stringListEncoding, Nat.add_assoc] using keysOk_exact allowed [] entries slack

end Lynx.Shen.GeneratedShenSyntax
