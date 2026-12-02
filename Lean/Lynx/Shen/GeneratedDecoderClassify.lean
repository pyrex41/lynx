module
public import Lynx.Shen.GeneratedDecoderInvert
namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem classify_send_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "send", .number 0, .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some output) :
    output = .symbol "invalid" ∨ ∃ event : PortableEvent, output = .list [.symbol "found", portableEventEncoding event] := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact Or.inr ⟨.send x, decoded.symm⟩
/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem classify_handle_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "handle", .number 0, .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some output) :
    output = .symbol "invalid" ∨ ∃ event : PortableEvent, output = .list [.symbol "found", portableEventEncoding event] := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact Or.inr ⟨.handle x, decoded.symm⟩

/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem classify_receive_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "receive", .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some output) :
    output = .symbol "invalid" ∨ ∃ event : PortableEvent, output = .list [.symbol "found", portableEventEncoding event] := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact Or.inr ⟨.receive x, decoded.symm⟩

/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem classify_exit_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "exit", .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some output) :
    output = .symbol "invalid" ∨ ∃ event : PortableEvent, output = .list [.symbol "found", portableEventEncoding event] := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; exact Or.inl (Option.some.inj decoded).symm
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact Or.inr ⟨.exit x, decoded.symm⟩


/-- The source event decoder either rejects or returns a portable event. -/
public theorem event_source_classifies (external : String → List SValue → Option SValue)
    (fuel : Nat) (node output : SValue)
    (decoded : runStepSource external (fuel + 20) "cr.event" [node] = some output) :
    output = .symbol "invalid" ∨ ∃ event : PortableEvent,
      output = .list [.symbol "found", portableEventEncoding event] := by
  rw [step_source_run] at decoded
  have route : callStep external (fuel + 20) "cr.event" [node] =
      (chooseStepClause eventProcedure.clauses [node]).bind (fun (body, bindings) => evalStep external (fuel + 19) body bindings) := by rfl
  rw [route] at decoded
  cases selected : chooseStepClause eventProcedure.clauses [node] with
  | none => simp [selected] at decoded
  | some pair =>
    rcases pair with ⟨body, bindings⟩
    rw [selected] at decoded
    obtain ⟨clause, member, rfl⟩ := selected_body_member eventProcedure.clauses [node] body bindings selected
    simp only [Option.bind_some] at decoded
    simp [eventProcedure] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [evalStep, stepToken, portableEventEncoding] at decoded
      exact Or.inr ⟨.self, decoded.symm⟩
    · exact classify_send_body external fuel bindings output decoded
    · exact classify_handle_body external fuel bindings output decoded
    · exact classify_receive_body external fuel bindings output decoded
    · exact classify_exit_body external fuel bindings output decoded
    · simp [evalStep, stepToken] at decoded
      exact Or.inl decoded.symm

end Lynx.Shen.GeneratedShenSyntax
