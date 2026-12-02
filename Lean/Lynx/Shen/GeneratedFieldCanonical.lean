module

public import Lynx.Shen.GeneratedFieldProof

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

public theorem fields_canonical (index event : SValue) :
    runFieldSource 14 "sd.fields?" [fieldObjectEncoding [("index", index), ("event", event)],
      .list [.string "index", .string "event"]] = some (.symbol "true") := by
  rw [field_source_run]
  rfl
public theorem fields_reversed (index event : SValue) :
    runFieldSource 14 "sd.fields?" [fieldObjectEncoding [("event", event), ("index", index)],
      .list [.string "index", .string "event"]] = some (.symbol "true") := by
  rw [field_source_run]
  rfl
public theorem fields_reject_duplicate (value event : SValue) :
    runFieldSource 14 "sd.fields?" [fieldObjectEncoding [("index", value), ("index", event)],
      .list [.string "index", .string "event"]] = some (.symbol "false") := by
  rw [field_source_run]
  rfl
public theorem fields_reject_extra (value event extra : SValue) :
    runFieldSource 20 "sd.fields?" [fieldObjectEncoding [("index", value), ("event", event), ("extra", extra)],
      .list [.string "index", .string "event"]] = some (.symbol "false") := by
  rw [field_source_run]
  rfl

/-- Non-string object keys fail the source field check. -/
public theorem fields_reject_nonstring (value : SValue) :
    runFieldSource 20 "sd.fields?" [.list [.symbol "jo", .list [.list [.symbol "index", value]]],
      .list [.string "index", .string "event"]] = some (.symbol "false") := by
  rw [field_source_run]
  rfl

/-- The canonical two-key object exposes its index value through source `sd.get`. -/
public theorem get_canonical_index (index event : SValue) :
    runFieldSource 14 "sd.get" [fieldObjectEncoding [("index", index), ("event", event)], .string "index"] = some index := by
  simpa [fieldLookup, lookupEncoding] using get_source_exact "index" [("index", index), ("event", event)] 0

public theorem get_canonical_event (index event : SValue) :
    runFieldSource 14 "sd.get" [fieldObjectEncoding [("index", index), ("event", event)], .string "event"] = some event := by
  simpa [fieldLookup, lookupEncoding] using get_source_exact "event" [("index", index), ("event", event)] 0

/-- Install the bounded source models for the two field callbacks. The closed
witness theorem uses only canonical two-key objects, within this fuel bound. -/
@[expose] public def withSourceFields (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "sd.fields?" then runFieldSource 14 "sd.fields?" args
  else if name = "sd.get" then runFieldSource 14 "sd.get" args
  else external name args

public theorem source_fields_canonical (external : String → List SValue → Option SValue) (index event : SValue) :
    withSourceFields external "sd.fields?" [fieldObjectEncoding [("index", index), ("event", event)],
      .list [.string "index", .string "event"]] = some (.symbol "true") := by
  simp only [withSourceFields, ↓reduceIte]
  exact fields_canonical index event

public theorem source_get_canonical_index (external : String → List SValue → Option SValue) (index event : SValue) :
    withSourceFields external "sd.get" [fieldObjectEncoding [("index", index), ("event", event)], .string "index"] = some index := by
  have ne : "sd.get" ≠ "sd.fields?" := by decide
  simp only [withSourceFields, ite_eq_right ne, ite_eq_left rfl, ite_true]
  exact get_canonical_index index event

public theorem source_get_canonical_event (external : String → List SValue → Option SValue) (index event : SValue) :
    withSourceFields external "sd.get" [fieldObjectEncoding [("index", index), ("event", event)], .string "event"] = some event := by
  have ne : "sd.get" ≠ "sd.fields?" := by decide
  simp only [withSourceFields, ite_eq_right ne, ite_eq_left rfl, ite_true]
  exact get_canonical_event index event

public theorem source_fields_preserve_dispatch (external : String → List SValue → Option SValue) (state : SValue) :
    withSourceFields external "crg.steps" [state] = external "crg.steps" [state] := by
  simp [withSourceFields]

end Lynx.Shen.GeneratedShenSyntax
