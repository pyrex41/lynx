module
public import Lynx.Shen.GeneratedDecoderInvert
public import Lynx.Shen.GeneratedDecoderClassify

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- For arbitrary external callbacks, any `found` result of the bounded source
step interpreter contains a portable index and event. This does not assert that
the callbacks model a concrete execution, or that such a result is reached. -/
public theorem source_step_inverts (external : String → List SValue → Option SValue)
    (node i e : SValue)
    (decoded : withSourceStep external "cr.step" [node] =
      some (.list [.symbol "found", i, e])) :
    ∃ index : Fin 2, ∃ event : PortableEvent,
      i = .integer (Int.ofNat index.val) ∧ e = portableEventEncoding event := by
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
                · rcases hec with rfl | ⟨event, rfl⟩
                  · change some (SValue.symbol "invalid") = _ at decoded
                    cases decoded
                  · change some (SValue.list [.symbol "found", .integer (Int.ofNat index.val),
                        portableEventEncoding event]) = _ at decoded
                    cases decoded
                    exact ⟨index, event, rfl, rfl⟩
      · by_cases hf : x = "false"
        · subst x; simp at decoded
        · simp [ht, hf] at decoded

end Lynx.Shen.GeneratedShenSyntax
