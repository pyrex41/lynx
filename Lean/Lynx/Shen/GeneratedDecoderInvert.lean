module
public import Lynx.Shen.GeneratedDecodedSound

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- Clause selection can only return the body of an existing clause. -/
public theorem selected_body_member (clauses : List Clause) (args : List SValue)
    (body : Syntax) (bindings : Bindings)
    (selected : chooseStepClause clauses args = some (body, bindings)) :
    ∃ clause ∈ clauses, clause.body = body := by
  induction clauses with
  | nil => simp [chooseStepClause] at selected
  | cons head rest ih =>
    simp only [chooseStepClause] at selected
    cases h : matchStepArgs head.patterns args [] with
    | none =>
      rw [h] at selected
      obtain ⟨clause, member, eq⟩ := ih selected
      exact ⟨clause, by simp [member], eq⟩
    | some vars =>
      rw [h] at selected
      have eq : head.body = body := by cases selected; rfl
      exact ⟨head, by simp, eq⟩

/-- A successful source index decoder can only return a portable index. -/
public theorem index_source_inverts (external : String → List SValue → Option SValue)
    (fuel : Nat) (node output : SValue)
    (decoded : runStepSource external (fuel + 10) "cr.index" [node] = some (.list [.symbol "found", output])) :
    ∃ index : Fin 2, output = .integer (Int.ofNat index.val) := by
  rw [step_source_run] at decoded
  have route : callStep external (fuel + 10) "cr.index" [node] =
      (chooseStepClause indexProcedure.clauses [node]).bind (fun (body, bindings) => evalStep external (fuel + 9) body bindings) := by
    rfl
  rw [route] at decoded
  cases selected : chooseStepClause indexProcedure.clauses [node] with
  | none => simp [selected] at decoded
  | some pair =>
    rcases pair with ⟨body, bindings⟩
    rw [selected] at decoded
    have member := selected_body_member indexProcedure.clauses [node] body bindings selected
    rcases member with ⟨clause, member, rfl⟩
    simp only [Option.bind_some] at decoded
    simp [indexProcedure] at member
    rcases member with rfl | rfl | rfl <;>
      simp [evalStep, stepToken] at decoded
    · exact ⟨0, decoded.symm⟩
    · exact ⟨1, decoded.symm⟩

/-- The source index decoder either rejects or returns a supported index. -/
public theorem index_source_classifies (external : String → List SValue → Option SValue)
    (fuel : Nat) (node output : SValue)
    (decoded : runStepSource external (fuel + 10) "cr.index" [node] = some output) :
    output = .symbol "invalid" ∨ ∃ index : Fin 2,
      output = .list [.symbol "found", .integer (Int.ofNat index.val)] := by
  rw [step_source_run] at decoded
  have route : callStep external (fuel + 10) "cr.index" [node] =
      (chooseStepClause indexProcedure.clauses [node]).bind (fun (body, bindings) => evalStep external (fuel + 9) body bindings) := by rfl
  rw [route] at decoded
  cases selected : chooseStepClause indexProcedure.clauses [node] with
  | none => simp [selected] at decoded
  | some pair =>
    rcases pair with ⟨body, bindings⟩
    rw [selected] at decoded
    obtain ⟨clause, member, rfl⟩ := selected_body_member indexProcedure.clauses [node] body bindings selected
    simp only [Option.bind_some] at decoded
    simp [indexProcedure] at member
    rcases member with rfl | rfl | rfl <;> simp [evalStep, stepToken] at decoded
    · exact Or.inr ⟨0, decoded.symm⟩
    · exact Or.inr ⟨1, decoded.symm⟩
    · exact Or.inl decoded.symm

/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem event_send_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "send", .number 0, .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some (.list [.symbol "found", output])) :
    ∃ event : PortableEvent, output = portableEventEncoding event := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact ⟨.send x, decoded.symm⟩
/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem event_handle_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "handle", .number 0, .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some (.list [.symbol "found", output])) :
    ∃ event : PortableEvent, output = portableEventEncoding event := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact ⟨.handle x, decoded.symm⟩

/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem event_receive_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "receive", .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some (.list [.symbol "found", output])) :
    ∃ event : PortableEvent, output = portableEventEncoding event := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact ⟨.receive x, decoded.symm⟩

/-- The guarded source event clauses can only return the appropriate portable event. -/
private theorem event_exit_body (external : String → List SValue → Option SValue)
    (fuel : Nat) (bindings : Bindings) (output : SValue)
    (decoded : evalStep external (fuel + 19)
      (.call "if" [.call "string?" [.variable "Name"],
        .list [.token "found", .list [.token "exit", .number 0,
          .list [.token "atom", .variable "Name"]]], .token "invalid"]) bindings =
      some (.list [.symbol "found", output])) :
    ∃ event : PortableEvent, output = portableEventEncoding event := by
  cases h : lookup "Name" bindings with
  | none => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; simp at decoded
  | some value =>
    cases value with
    | symbol x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | integer x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | list x => simp only [evalStep, h, Bind.bind, Option.bind] at decoded; change some (SValue.symbol "invalid") = _ at decoded; simp at decoded
    | string x =>
      simp [evalStep, h, stepToken, portableEventEncoding] at decoded
      exact ⟨.exit x, decoded.symm⟩

/-- A successful source event decoder returns a portable event encoding. -/
public theorem event_source_inverts (external : String → List SValue → Option SValue)
    (fuel : Nat) (node output : SValue)
    (decoded : runStepSource external (fuel + 20) "cr.event" [node] = some (.list [.symbol "found", output])) :
    ∃ event : PortableEvent, output = portableEventEncoding event := by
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
      exact ⟨.self, decoded.symm⟩
    · exact event_send_body external fuel bindings output decoded
    · exact event_handle_body external fuel bindings output decoded
    · exact event_receive_body external fuel bindings output decoded
    · exact event_exit_body external fuel bindings output decoded
    · simp [evalStep, stepToken] at decoded

end Lynx.Shen.GeneratedShenSyntax
