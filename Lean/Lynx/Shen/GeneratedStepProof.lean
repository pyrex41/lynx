module

public import Lynx.Shen.GeneratedStepEval

namespace Lynx.Shen.GeneratedShenSyntax

/-- Already-decoded Shen JSON transport for the portable event grammar. -/
@[expose] public def portableEventTransport (event : PortableEvent) : SValue :=
  let zero := SValue.list [.symbol "ji", .string "0"]
  let atom := fun value => SValue.list [.symbol "ja", .list [.string "atom", .string value]]
  match event with
  | .self => .list [.symbol "ja", .list [.string "self", zero]]
  | .send value => .list [.symbol "ja", .list [.string "send", zero, zero, atom value]]
  | .handle value => .list [.symbol "ja", .list [.string "handle", zero, zero, atom value]]
  | .receive value => .list [.symbol "ja", .list [.string "receive", zero, atom value]]
  | .exit value => .list [.symbol "ja", .list [.string "exit", zero, atom value]]

@[expose] public def portableIndexTransport : Nat → SValue
  | 0 => .list [.symbol "ji", .string "0"]
  | 1 => .list [.symbol "ji", .string "1"]
  | _ => .symbol "unsupported-index"

/-- Every portable typed event decodes to its established driver encoding. -/
public theorem event_source_decodes (external : String → List SValue → Option SValue)
    (fuel : Nat) (event : PortableEvent) :
    runStepSource external (fuel + 20) "cr.event" [portableEventTransport event] =
      some (.list [.symbol "found", portableEventEncoding event]) := by
  rw [step_source_run]
  cases event <;> rfl

/-- Both portable indices decode to their numeric driver representation. -/
public theorem index_source_decodes (external : String → List SValue → Option SValue)
    (fuel index : Nat) (portable : index < 2) :
    runStepSource external (fuel + 10) "cr.index" [portableIndexTransport index] =
      some (.list [.symbol "found", .integer (Int.ofNat index)]) := by
  rw [step_source_run]
  cases index with
  | zero => rfl
  | succ index => cases index with
    | zero => rfl
    | succ index => omega

/-- Non-string atom payloads and forged process identifiers are rejected. -/
public theorem event_source_rejects_nonstring (external : String → List SValue → Option SValue)
    (fuel : Nat) :
    runStepSource external (fuel + 20) "cr.event" [.list [.symbol "ja", .list [.string "exit",
      .list [.symbol "ji", .string "0"], .list [.symbol "ja", .list [.string "atom", .symbol "fake"]]]]] =
      some (.symbol "invalid") := by
  rw [step_source_run]
  rfl

public theorem event_source_rejects_forged_pid (external : String → List SValue → Option SValue)
    (fuel : Nat) :
    runStepSource external (fuel + 20) "cr.event" [.list [.symbol "ja", .list [.string "self",
      .list [.symbol "ji", .string "1"]]]] = some (.symbol "invalid") := by
  rw [step_source_run]
  rfl

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
public theorem step_source_decodes (external : String → List SValue → Option SValue) (fuel : Nat) (node : SValue)
    (index : Nat) (event : PortableEvent) (portable : index < 2)
    (fields : external "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "true"))
    (getIndex : external "sd.get" [node, .string "index"] = some (portableIndexTransport index))
    (getEvent : external "sd.get" [node, .string "event"] = some (portableEventTransport event)) :
    runStepSource external (fuel + 40) "cr.step" [node] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
  rw [step_source_run]
  conv =>
    lhs
    unfold callStep
    simp [stepProcedures, eventProcedure, indexProcedure, stepValuesProcedure, stepProcedure,
      chooseStepClause, matchStepArgs, matchStep, matchStepList,
      Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalStep, stepToken, quoted]
  have hf : callStep external (fuel + 37) "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "true") := by
    change external "sd.fields?" [node, .list [.string "index", .string "event"]] = _
    exact fields
  have hg1 : callStep external (fuel + 35) "sd.get" [node, .string "index"] = some (portableIndexTransport index) := by
    change external "sd.get" [node, .string "index"] = _
    exact getIndex
  have hg2 : callStep external (fuel + 35) "sd.get" [node, .string "event"] = some (portableEventTransport event) := by
    change external "sd.get" [node, .string "event"] = _
    exact getEvent
  have hi : callStep external (fuel + 36) "cr.index" [portableIndexTransport index] =
      some (.list [.symbol "found", .integer (Int.ofNat index)]) := by
    have h := index_source_decodes external (fuel + 26) index portable
    rw [step_source_run] at h
    simpa [Nat.add_assoc] using h
  have he : callStep external (fuel + 36) "cr.event" [portableEventTransport event] =
      some (.list [.symbol "found", portableEventEncoding event]) := by
    have h := event_source_decodes external (fuel + 16) event
    rw [step_source_run] at h
    simpa [Nat.add_assoc] using h
  have hv : callStep external (fuel + 37) "cr.step-values"
      [.list [.symbol "found", .integer (Int.ofNat index)], .list [.symbol "found", portableEventEncoding event]] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by rfl
  rw [hf, hg1]
  simp only [Option.bind_some]
  rw [hi, hg2]
  simp only [Option.bind_some]
  rw [he]
  simp only [Option.bind_some]
  exact hv

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
/-- A failed object-field check rejects the step before any lookup. -/
public theorem step_source_rejects_fields (external : String → List SValue → Option SValue)
    (fuel : Nat) (node : SValue)
    (fields : external "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "false")) :
    runStepSource external (fuel + 40) "cr.step" [node] = some (.symbol "invalid") := by
  rw [step_source_run]
  conv =>
    lhs
    unfold callStep
    simp [stepProcedures, eventProcedure, indexProcedure, stepValuesProcedure, stepProcedure,
      chooseStepClause, matchStepArgs, matchStep, matchStepList,
      Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalStep, stepToken, quoted]
  have hf : callStep external (fuel + 37) "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "false") := by
    change external "sd.fields?" [node, .list [.string "index", .string "event"]] = _
    exact fields
  rw [hf]
  rfl

/-- Install the exact source step interpreter at the decoder callback
boundary; object-field operations remain explicit in the supplied callback. -/
@[expose] public def withSourceStep (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "cr.step" then runStepSource external 40 "cr.step" args else external name args

public theorem source_step_contract (external : String → List SValue → Option SValue) (node : SValue)
    (index : Nat) (event : PortableEvent) (portable : index < 2)
    (fields : external "sd.fields?" [node, .list [.string "index", .string "event"]] = some (.symbol "true"))
    (getIndex : external "sd.get" [node, .string "index"] = some (portableIndexTransport index))
    (getEvent : external "sd.get" [node, .string "event"] = some (portableEventTransport event)) :
    withSourceStep external "cr.step" [node] =
      some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding event]) := by
  simp only [withSourceStep, ↓reduceIte]
  exact step_source_decodes external 0 node index event portable fields getIndex getEvent

public theorem source_step_preserves_dispatch (external : String → List SValue → Option SValue) (state : SValue) :
    withSourceStep external "crg.steps" [state] = external "crg.steps" [state] := by
  simp [withSourceStep]

end Lynx.Shen.GeneratedShenSyntax
