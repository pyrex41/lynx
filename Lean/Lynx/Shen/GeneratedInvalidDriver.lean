module
public import Lynx.Shen.GeneratedDecoderClassify

namespace Lynx.Shen.GeneratedShenSyntax
set_option maxRecDepth 1024
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- The exact source decision rejects an invalid decoded step. -/
public theorem source_decision_invalid (external : String → List SValue → Option SValue) :
    sourceCallbacks external "crg.decision"
      [.symbol "false", .symbol "true", .symbol "false", .symbol "true", .symbol "true"] =
      some (.symbol "invalid-step") := by
  unfold sourceCallbacks withSourcePrimitives withSourceDecision
  simp only [String.reduceEq, ↓reduceIte, decodeDriverBool, Bind.bind, Option.bind]
  rw [decision_source_exact]
  rfl

/-- The source driver rejects `invalid` before attempting to pick a branch. -/
public theorem driver_next_invalid (external : String → List SValue → Option SValue) (fuel : Nat)
    (steps more goal depth : SValue)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "false", .symbol "true", .symbol "true"] =
      some (.symbol "invalid-step")) :
    callDriver external (fuel + 12) "cr.next" [.symbol "invalid", steps, more, goal, depth] =
      some (.list [.symbol "rejected", .symbol "invalid-step"]) := by
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
      nextProcedure, chooseDriverClause, matchDriverArgs, matchDriver, matchDriverList,
      bindDriver, lookup, evalDriver]
  have found : callDriver external (fuel + 8) "cr.step-found?" [.symbol "invalid"] = some (.symbol "false") := by rfl
  have routed : callDriver external (fuel + 9) "crg.decision"
      [.symbol "false", .symbol "true", .symbol "false", .symbol "true", .symbol "true"] = some (.symbol "invalid-step") := by
    change external "crg.decision" _ = _
    exact decision
  rw [found]
  simp only [Option.bind_some]
  rw [routed]
  rfl

/-- A nonempty replay whose decoder returns invalid cannot produce a witness.
The dispatcher may block; if it returns, the driver rejects the step. -/
public theorem driver_invalid_step_rejects (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue) (steps : SValue)
    (decode : external "cr.step" [node] = some (.symbol "invalid"))
    (dispatch : external "crg.steps" [state] = some steps)
    (continueDecision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step"))
    (invalidDecision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "false", .symbol "true", .symbol "true"] =
      some (.symbol "invalid-step")) :
    runDriverSource external (fuel + 20) "cr.replay" [.list (node :: more), state, goal, .integer (depth + 1)] =
      some (.list [.symbol "rejected", .symbol "invalid-step"]) := by
  rw [driver_source_run]
  have h1 := driver_replay_continue external (fuel + 8) depth node state goal more continueDecision
  simp only [Nat.add_assoc] at h1
  rw [h1]
  have h2 := driver_start_step external (fuel + 8) node state goal (.integer (depth + 1)) more
  simp only [Nat.add_assoc] at h2
  rw [h2]
  have hstep : callDriver external (fuel + 15) "cr.step" [node] = some (.symbol "invalid") := by
    change external "cr.step" [node] = _
    exact decode
  have hsteps : callDriver external (fuel + 15) "crg.steps" [state] = some steps := by
    change external "crg.steps" [state] = _
    exact dispatch
  rw [hstep, hsteps]
  simp only [Option.bind_some]
  have reject := driver_next_invalid external (fuel + 4) steps (.list more) goal (.integer (depth + 1)) invalidDecision
  simpa [Nat.add_assoc] using reject

/-- Missing decoder output blocks the modeled driver rather than witnessing. -/
public theorem driver_blocked_decoder (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue)
    (decode : external "cr.step" [node] = none)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step")) :
    runDriverSource external (fuel + 20) "cr.replay" [.list (node :: more), state, goal, .integer (depth + 1)] = none := by
  rw [driver_source_run]
  have h1 := driver_replay_continue external (fuel + 8) depth node state goal more decision
  simp only [Nat.add_assoc] at h1
  rw [h1]
  have h2 := driver_start_step external (fuel + 8) node state goal (.integer (depth + 1)) more
  simp only [Nat.add_assoc] at h2
  rw [h2]
  have hstep : callDriver external (fuel + 15) "cr.step" [node] = none := by
    change external "cr.step" [node] = _
    exact decode
  rw [hstep]
  rfl

/-- An invalid step with blocked dispatch also cannot produce a witness. -/
public theorem driver_invalid_blocked_dispatch (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue)
    (decode : external "cr.step" [node] = some (.symbol "invalid"))
    (dispatch : external "crg.steps" [state] = none)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step")) :
    runDriverSource external (fuel + 20) "cr.replay" [.list (node :: more), state, goal, .integer (depth + 1)] = none := by
  rw [driver_source_run]
  have h1 := driver_replay_continue external (fuel + 8) depth node state goal more decision
  simp only [Nat.add_assoc] at h1
  rw [h1]
  have h2 := driver_start_step external (fuel + 8) node state goal (.integer (depth + 1)) more
  simp only [Nat.add_assoc] at h2
  rw [h2]
  have hstep : callDriver external (fuel + 15) "cr.step" [node] = some (.symbol "invalid") := by
    change external "cr.step" [node] = _
    exact decode
  have hsteps : callDriver external (fuel + 15) "crg.steps" [state] = none := by
    change external "crg.steps" [state] = _
    exact dispatch
  rw [hstep, hsteps]
  rfl

/-- With source callbacks installed, a decoded invalid step cannot witness,
whether the dispatcher returns or blocks. -/
public theorem source_driver_invalid_not_witness (external : String → List SValue → Option SValue)
    (fuel depth : Nat) (node state goal : SValue) (more : List SValue)
    (decode : external "cr.step" [node] = some (.symbol "invalid")) :
    runDriverSource (sourceCallbacks external) (fuel + 20) "cr.replay"
      [.list (node :: more), state, goal, .integer (depth + 1)] ≠ some (.list [.symbol "witness"]) := by
  have d : sourceCallbacks external "cr.step" [node] = some (.symbol "invalid") := by
    simpa [sourceCallbacks, withSourcePrimitives, withSourceDecision, withSourcePick] using decode
  have yes : sourceCallbacks external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step") := by
    simpa [sourceCallbacks] using source_primitives_preserve_decision (withSourcePick external)
  have no := source_decision_invalid external
  cases hs : sourceCallbacks external "crg.steps" [state] with
  | none =>
    rw [driver_invalid_blocked_dispatch _ fuel depth node state goal more d hs yes]
    simp
  | some steps =>
    rw [driver_invalid_step_rejects _ fuel depth node state goal more steps d hs yes no]
    simp

end Lynx.Shen.GeneratedShenSyntax
