module
public import Lynx.Shen.GeneratedDecodedSound

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 150000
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

end Lynx.Shen.GeneratedShenSyntax
