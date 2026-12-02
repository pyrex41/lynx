module

public import Lynx.Shen.GeneratedDriverEventProof

/-! Contracts and compositional steps for the modeled driver. External
callbacks still require proofs against their loaded implementations. -/
namespace Lynx.Shen.GeneratedShenSyntax
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

public theorem driver_start_step (external : String → List SValue → Option SValue) (fuel : Nat)
    (step state goal depth : SValue) (more : List SValue) :
    callDriver external (fuel + 10) "cr.start-route"
      [.symbol "continue-step", .list (step :: more), state, goal, depth] =
      (callDriver external (fuel + 7) "cr.step" [step]).bind (fun decoded =>
        (callDriver external (fuel + 7) "crg.steps" [state]).bind (fun steps =>
          callDriver external (fuel + 8) "cr.next" [decoded, steps, .list more, goal, depth])) := by
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, chooseDriverClause, matchDriverArgs,
      matchDriver, matchDriverList, matchDriverPrefix, bindDriver, lookup, evalDriver]
  cases callDriver external (fuel + 7) "cr.step" [step] <;>
    cases callDriver external (fuel + 7) "crg.steps" [state] <;> rfl

public theorem driver_next_valid (external : String → List SValue → Option SValue) (fuel : Nat)
    (index event steps more goal depth : SValue)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step")) :
    callDriver external (fuel + 12) "cr.next"
      [.list [.symbol "found", index, event], steps, more, goal, depth] =
      callDriver external (fuel + 10) "cr.step-route"
        [.symbol "continue-step", .list [.symbol "found", index, event], steps, more, goal, depth] := by
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
      nextProcedure, chooseDriverClause, matchDriverArgs, matchDriver, matchDriverList,
      bindDriver, lookup, evalDriver]
  have found : callDriver external (fuel + 8) "cr.step-found?"
      [.list [.symbol "found", index, event]] = some (.symbol "true") := by
    simpa [driver_source_run, Nat.add_assoc] using source_step_found external (fuel + 6) index event
  have routed : callDriver external (fuel + 9) "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step") := by
    change external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = _
    exact decision
  rw [found]
  simp only [Option.bind_some]
  rw [routed]
  rfl

private theorem driver_transition_found (external : String → List SValue → Option SValue) (fuel : Nat) (event next : SValue) :
    callDriver external (fuel + 2) "cr.transition-found?"
      [.list [.symbol "found", .list [.symbol "transition", event, next]]] = some (.symbol "true") := by
  rfl

public theorem driver_selected_equal (external : String → List SValue → Option SValue) (fuel : Nat)
    (actual expected : PortableEvent) (next more goal depth : SValue)
    (equal : actual = expected)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step")) :
    callDriver external (fuel + 12) "cr.selected"
      [.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]],
        portableEventEncoding expected, more, goal, depth] =
      callDriver external (fuel + 10) "cr.selection-route"
        [.symbol "continue-step", .list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]], more, goal, depth] := by
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
      nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, selectedProcedure,
      chooseDriverClause, matchDriverArgs, matchDriver, matchDriverList, bindDriver, lookup, evalDriver]
  have found : callDriver external (fuel + 8) "cr.transition-found?"
      [.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]]] =
        some (.symbol "true") := by rfl
  have eventH : callDriver external (fuel + 8) "cr.event-matches?"
      [.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]],
        portableEventEncoding expected] = some (.symbol "true") := by
    have h := source_portable_event_exact external (fuel + 6) actual expected next
    rw [driver_source_run] at h
    subst expected
    simpa [boolValue, Nat.add_assoc] using h
  have routed : callDriver external (fuel + 9) "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step") := by
    change external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = _
    exact decision
  rw [found, eventH]
  simp only [Option.bind_some]
  rw [routed]
  rfl

public theorem driver_replay_continue (external : String → List SValue → Option SValue) (fuel depth : Nat)
    (step state goal : SValue) (more : List SValue)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step")) :
    callDriver external (fuel + 12) "cr.replay" [.list (step :: more), state, goal, .integer (depth + 1)] =
      callDriver external (fuel + 10) "cr.start-route" [.symbol "continue-step", .list (step :: more), state, goal, .integer (depth + 1)] := by
  have h := source_replay_route external (fuel + 2) (.list (step :: more)) state goal (Int.ofNat (depth + 1))
  rw [driver_source_run] at h
  simp [driverEquals, boolValue] at h
  have route : callDriver external (fuel + 2 + 7) "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step") := by
    change external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = _
    exact decision
  rw [route] at h
  simpa [Nat.add_assoc] using h

public theorem source_driver_step (external : String → List SValue → Option SValue) (fuel depth : Nat)
    (step state goal index next : SValue) (more steps : List SValue) (actual expected : PortableEvent)
    (equal : actual = expected)
    (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "continue-step"))
    (decode : external "cr.step" [step] = some (.list [.symbol "found", index, portableEventEncoding expected]))
    (dispatch : external "crg.steps" [state] = some (.list steps))
    (pick : external "crg.pick" [index, .list steps] = some (.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]]))
    (decrement : external "crg.decrement" [.integer (depth + 1)] = some (.integer depth)) :
    runDriverSource external (fuel + 20) "cr.replay" [.list (step :: more), state, goal, .integer (depth + 1)] =
      callDriver external (fuel + 8) "cr.replay" [.list more, next, goal, .integer depth] := by
  rw [driver_source_run]
  have h1 := driver_replay_continue external (fuel + 8) depth step state goal more decision
  simp only [Nat.add_assoc] at h1
  rw [h1]
  have h2 := driver_start_step external (fuel + 8) step state goal (.integer (depth + 1)) more
  simp only [Nat.add_assoc] at h2
  rw [h2]
  have hstep : callDriver external (fuel + 15) "cr.step" [step] = some (.list [.symbol "found", index, portableEventEncoding expected]) := by
    change external "cr.step" [step] = _
    exact decode
  have hsteps : callDriver external (fuel + 15) "crg.steps" [state] = some (.list steps) := by
    change external "crg.steps" [state] = _
    exact dispatch
  rw [hstep, hsteps]
  simp only [Option.bind_some]
  have h3 := driver_next_valid external (fuel + 4) index (portableEventEncoding expected) (.list steps) (.list more) goal (.integer (depth + 1)) decision
  simp only [Nat.add_assoc] at h3
  rw [h3]
  have h4 := source_step_selection external (fuel + 4) index (portableEventEncoding expected) (.list steps) (.list more) goal (.integer (depth + 1))
  rw [driver_source_run] at h4
  simp only [Nat.add_assoc] at h4
  rw [h4]
  have hpick : callDriver external (fuel + 11) "crg.pick" [index, .list steps] = some (.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]]) := by
    change external "crg.pick" [index, .list steps] = _
    exact pick
  rw [hpick]
  simp only [Option.bind_some]
  rw [driver_selected_equal external fuel actual expected next (.list more) goal (.integer (depth + 1)) equal decision]
  have h5 := source_continue_decrements external fuel (portableEventEncoding actual) next (.list more) goal (.integer (depth + 1))
  rw [driver_source_run] at h5
  rw [h5]
  have hdec : callDriver external (fuel + 7) "crg.decrement" [.integer (depth + 1)] = some (.integer depth) := by
    change external "crg.decrement" [.integer (depth + 1)] = _
    exact decrement
  rw [hdec]
  rfl

public theorem driver_start_terminal (external : String → List SValue → Option SValue) (fuel : Nat)
    (state goal depth : SValue) :
    callDriver external (fuel + 10) "cr.start-route" [.symbol "terminal", .list [], state, goal, depth] =
      callDriver external (fuel + 8) "cr.finished" [state, goal] := by
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, chooseDriverClause, matchDriverArgs,
      matchDriver, matchDriverList, matchDriverPrefix, bindDriver, lookup, evalDriver]
public theorem driver_replay_empty (external : String → List SValue → Option SValue) (fuel depth : Nat) (state goal : SValue)
    (decision : external "crg.decision" [.symbol "true", boolValue (Int.ofNat depth > 0),
      .symbol "true", .symbol "true", .symbol "true"] = some (.symbol "terminal")) :
    callDriver external (fuel + 12) "cr.replay" [.list [], state, goal, .integer depth] =
      callDriver external (fuel + 8) "cr.finished" [state, goal] := by
  have h := source_replay_route external (fuel + 2) (.list []) state goal (Int.ofNat depth)
  rw [driver_source_run] at h
  simp only [driverEquals, boolValue] at h
  have route : callDriver external (fuel + 2 + 7) "crg.decision"
      [.symbol "true", boolValue (Int.ofNat depth > 0), .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "terminal") := by
    change external "crg.decision" [.symbol "true", boolValue (Int.ofNat depth > 0),
      .symbol "true", .symbol "true", .symbol "true"] = _
    exact decision
  simp only [boolValue] at route
  simp only [ite_true] at h

  rw [route] at h
  simp only [Option.bind_some, Nat.add_assoc, Nat.reduceAdd] at h
  rw [driver_start_terminal external fuel state goal (.integer (Int.ofNat depth))] at h
  simpa [Nat.add_assoc] using h

end Lynx.Shen.GeneratedShenSyntax
