module

import Lynx.Shen.SourceStepInversion
import Lynx.Shen.GeneratedInvalidDriver
import Lynx.Shen.GeneratedDecodedSound
import all LynxTest.ShenRawReplayProof
public meta import LynxTest.ProofAudit

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Every unblocked source step is either invalid or a portable found triple,
    independently of the external callbacks. -/
theorem source_step_classifies (external : String → List SValue → Option SValue)
    (node value : SValue)
    (decoded : withSourceStep external "cr.step" [node] = some value) :
    value = .symbol "invalid" ∨ ∃ (index : Fin 2) (event : PortableEvent),
      value = .list [.symbol "found", .integer (Int.ofNat index.val), portableEventEncoding event] := by
  simp only [withSourceStep, ↓reduceIte, step_source_run] at decoded
  conv at decoded =>
    lhs
    unfold callStep
    simp [stepProcedures, eventProcedure, indexProcedure, stepValuesProcedure, stepProcedure,
      chooseStepClause, matchStepArgs, matchStep, matchStepList,
      Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalStep, stepToken, quoted]
  cases hf : callStep external 37 "sd.fields?" [node, .list [.string "index", .string "event"]] with
  | none => simp [hf] at decoded
  | some field =>
    simp only [hf, Option.bind_some] at decoded
    cases field with
    | integer x => simp at decoded
    | string x => simp at decoded
    | list x => simp at decoded
    | symbol x =>
      by_cases ht : x = "true"
      · subst x
        simp only at decoded
        cases hg : callStep external 35 "sd.get" [node, .string "index"] with
        | none => simp [hg] at decoded
        | some iv =>
          simp only [hg, Option.bind_some] at decoded
          cases hi : callStep external 36 "cr.index" [iv] with
          | none => simp [hi] at decoded
          | some io =>
            simp only [hi, Option.bind_some] at decoded
            cases hh : callStep external 35 "sd.get" [node, .string "event"] with
            | none => simp [hh] at decoded
            | some ev =>
              simp only [hh, Option.bind_some] at decoded
              cases he : callStep external 36 "cr.event" [ev] with
              | none => simp [he] at decoded
              | some eo =>
                simp only [he, Option.bind_some] at decoded
                have hic := index_source_classifies external 26 iv io (by
                  rw [step_source_run]; exact hi)
                have hec := event_source_classifies external 16 ev eo (by
                  rw [step_source_run]; exact he)
                rcases hic with rfl | ⟨index, rfl⟩
                · change some (SValue.symbol "invalid") = _ at decoded
                  cases decoded
                  exact Or.inl rfl
                · rcases hec with rfl | ⟨event, rfl⟩
                  · change some (SValue.symbol "invalid") = _ at decoded
                    cases decoded
                    exact Or.inl rfl
                  · change some (SValue.list [.symbol "found", .integer (Int.ofNat index.val),
                        portableEventEncoding event]) = _ at decoded
                    cases decoded
                    exact Or.inr ⟨index, event, rfl⟩
      · by_cases hf : x = "false"
        · subst x; simp at decoded; exact Or.inl decoded.symm
        · simp [ht, hf] at decoded

/-- A successful nonempty raw replay necessarily decodes its first node as a
    portable found triple. -/
theorem raw_success_decoder_found
    (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue)
    (success : runDriverSource (sourceCallbacks (withSourceStep (withSourceFields (withSourceDispatch external))))
      (fuel + 20) "cr.replay" [.list (node :: more), state, goal, .integer ((depth : Int) + 1)] =
        some (.list [.symbol "witness"])) :
    ∃ (index : Fin 2) (event : PortableEvent),
      withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] =
        some (.list [.symbol "found", .integer (Int.ofNat index.val), portableEventEncoding event]) := by
  obtain ⟨unblocked, valid⟩ := raw_success_decoder_not_blocked_or_invalid external fuel depth node state goal more success
  cases h : withSourceStep (withSourceFields (withSourceDispatch external)) "cr.step" [node] with
  | none => exact False.elim (unblocked h)
  | some value =>
    rcases source_step_classifies _ node value h with invalid | ⟨index, event, found⟩
    · subst value
      exact False.elim (valid h)
    · subst value
      exact ⟨index, event, rfl⟩

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``source_step_classifies
  LynxTest.ProofAudit.checkDeclaration ``raw_success_decoder_found

end Lynx.Shen.GeneratedShenSyntax
