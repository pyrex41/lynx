module

public import Lynx.Shen.GeneratedDriverEval

namespace Lynx.Shen.GeneratedShenSyntax

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

@[expose] public def driverSourcesOk : Bool :=
  procedureSourceMatches driverSource0 replayProcedure &&
  procedureSourceMatches driverSource1 startRouteProcedure &&
  procedureSourceMatches driverSource2 stepFoundProcedure &&
  procedureSourceMatches driverSource3 nextProcedure &&
  procedureSourceMatches driverSource4 stepRouteProcedure &&
  procedureSourceMatches driverSource5 transitionFoundProcedure &&
  procedureSourceMatches driverSource6 eventMatchesProcedure &&
  procedureSourceMatches driverSource7 selectedProcedure &&
  procedureSourceMatches driverSource8 selectionRouteProcedure &&
  procedureSourceMatches driverSource9 finishedProcedure

public theorem driver_sources_ok : driverSourcesOk = true := by
  simp only [driverSourcesOk, replay_source_tokens, startRoute_source_tokens, stepFound_source_tokens,
    next_source_tokens, stepRoute_source_tokens, transitionFound_source_tokens, eventMatches_source_tokens,
    selected_source_tokens, selectionRoute_source_tokens, finished_source_tokens, Bool.and_self]

@[expose] public def runDriverSource (external : String → List SValue → Option SValue)
    (fuel : Nat) (name : String) (args : List SValue) : Option SValue :=
  if driverSourcesOk then callDriver external fuel name args else none

public theorem driver_source_run (external : String → List SValue → Option SValue)
    (fuel : Nat) (name : String) (args : List SValue) :
    runDriverSource external fuel name args = callDriver external fuel name args := by
  simp [runDriverSource, driver_sources_ok]

public theorem source_step_found (external : String → List SValue → Option SValue)
    (fuel : Nat) (index event : SValue) :
    runDriverSource external (fuel + 2) "cr.step-found?" [.list [.symbol "found", index, event]] =
      some (.symbol "true") := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    chooseDriverClause, matchDriverArgs, matchDriver, matchDriverList, evalDriver]

public theorem source_transition_missing (external : String → List SValue → Option SValue)
    (fuel : Nat) :
    runDriverSource external (fuel + 2) "cr.transition-found?" [.symbol "missing"] = some (.symbol "false") := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    nextProcedure, stepRouteProcedure, transitionFoundProcedure, chooseDriverClause, matchDriverArgs,
    matchDriver, matchDriverList, evalDriver]

public theorem source_event_mismatch (external : String → List SValue → Option SValue)
    (fuel : Nat) (actual expected next : SValue) (different : samePortableEvent actual expected = false) :
    runDriverSource external (fuel + 2) "cr.event-matches?"
      [.list [.symbol "found", .list [.symbol "transition", actual, next]], expected] = some (.symbol "false") := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, chooseDriverClause,
    matchDriverArgs, matchDriver, matchDriverList, bindDriver, lookup, evalDriver, different]

public theorem source_event_match (external : String → List SValue → Option SValue)
    (fuel : Nat) (event next : SValue) (same : samePortableEvent event event = true) :
    runDriverSource external (fuel + 2) "cr.event-matches?"
      [.list [.symbol "found", .list [.symbol "transition", event, next]], event] = some (.symbol "true") := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, chooseDriverClause,
    matchDriverArgs, matchDriver, matchDriverList, bindDriver, lookup, evalDriver, same]

public theorem source_selection_mismatch (external : String → List SValue → Option SValue)
    (fuel : Nat) (selected more goal depth : SValue) :
    runDriverSource external (fuel + 4) "cr.selection-route"
      [.symbol "mismatch", selected, more, goal, depth] =
      some (.list [.symbol "rejected", .symbol "transition-mismatch"]) := by
  rw [driver_source_run]
  rfl

public theorem source_fuel_rejected (external : String → List SValue → Option SValue)
    (fuel : Nat) (step state goal depth : SValue) (more : List SValue) :
    runDriverSource external (fuel + 4) "cr.start-route"
      [.symbol "fuel", .list (step :: more), state, goal, depth] =
      some (.list [.symbol "rejected", .symbol "fuel"]) := by
  rw [driver_source_run]
  rfl

public theorem source_invalid_step (external : String → List SValue → Option SValue)
    (fuel : Nat) (step steps more goal depth : SValue) :
    runDriverSource external (fuel + 4) "cr.step-route"
      [.symbol "invalid-step", step, steps, more, goal, depth] =
      some (.list [.symbol "rejected", .symbol "invalid-step"]) := by
  rw [driver_source_run]
  rfl

public theorem source_nonterminal_rejected (external : String → List SValue → Option SValue)
    (fuel : Nat) (goal : SValue) :
    runDriverSource external (fuel + 4) "cr.finished" [.symbol "not-a-configuration", goal] =
      some (.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) := by
  rw [driver_source_run]
  rfl

/-- Terminal atom testing is delegated to the generated atom-goal primitive. -/
public theorem source_terminal (external : String → List SValue → Option SValue)
    (fuel : Nat) (actual goal : SValue) (env code queue mailbox : SValue)
    (comparison : external "crg.atom-goal" [actual, goal] = some (.symbol "true")) :
    runDriverSource external (fuel + 10) "cr.finished"
      [.list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        env, code, queue, mailbox, .list [.symbol "done", .list [.symbol "atom", actual]]]]], goal] =
      some (.list [.symbol "witness"]) := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, selectedProcedure,
    selectionRouteProcedure, finishedProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
    matchDriverList, bindDriver, lookup, evalDriver, comparison]

/-- Terminal atom testing is delegated to the generated atom-goal primitive. -/
public theorem source_terminal_wrong_goal (external : String → List SValue → Option SValue)
    (fuel : Nat) (actual goal : SValue) (env code queue mailbox : SValue)
    (comparison : external "crg.atom-goal" [actual, goal] = some (.symbol "false")) :
    runDriverSource external (fuel + 10) "cr.finished"
      [.list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
        env, code, queue, mailbox, .list [.symbol "done", .list [.symbol "atom", actual]]]]], goal] =
      some (.list [.symbol "rejected", .symbol "not-terminal-or-goal"]) := by
  rw [driver_source_run]
  simp [callDriver, driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
    nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, selectedProcedure,
    selectionRouteProcedure, finishedProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
    matchDriverList, bindDriver, lookup, evalDriver, comparison]

public theorem source_step_selection (external : String → List SValue → Option SValue) (fuel : Nat)
    (index event steps more goal depth : SValue) :
    runDriverSource external (fuel + 10) "cr.step-route"
      [.symbol "continue-step", .list [.symbol "found", index, event], steps, more, goal, depth] =
      (callDriver external (fuel + 7) "crg.pick" [index, steps]).bind
        (fun picked => callDriver external (fuel + 8) "cr.selected" [picked, event, more, goal, depth]) := by
  rw [driver_source_run]
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
      nextProcedure, stepRouteProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
      matchDriverList, bindDriver, lookup, evalDriver]
  cases callDriver external (fuel + 7) "crg.pick" [index, steps] <;> rfl

public theorem source_continue_decrements (external : String → List SValue → Option SValue) (fuel : Nat)
    (event next more goal depth : SValue) :
    runDriverSource external (fuel + 10) "cr.selection-route"
      [.symbol "continue-step", .list [.symbol "found", .list [.symbol "transition", event, next]], more, goal, depth] =
      (callDriver external (fuel + 7) "crg.decrement" [depth]).bind
        (fun remaining => callDriver external (fuel + 8) "cr.replay" [more, next, goal, remaining]) := by
  rw [driver_source_run]
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, startRouteProcedure, stepFoundProcedure,
      nextProcedure, stepRouteProcedure, transitionFoundProcedure, eventMatchesProcedure, selectedProcedure,
      selectionRouteProcedure, chooseDriverClause, matchDriverArgs, matchDriver, matchDriverList,
      bindDriver, lookup, evalDriver]
  cases callDriver external (fuel + 7) "crg.decrement" [depth] <;> rfl

public theorem source_replay_route (external : String → List SValue → Option SValue) (fuel : Nat)
    (trace state goal : SValue) (depth : Int) :
    runDriverSource external (fuel + 10) "cr.replay" [trace, state, goal, .integer depth] =
      (callDriver external (fuel + 7) "crg.decision"
        [boolValue (driverEquals trace (.list [])), boolValue (depth > 0), .symbol "true", .symbol "true", .symbol "true"]).bind
        (fun route => callDriver external (fuel + 8) "cr.start-route" [route, trace, state, goal, .integer depth]) := by
  rw [driver_source_run]
  conv =>
    lhs
    unfold callDriver
    simp [driverProcedures, replayProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
      bindDriver, lookup, evalDriver]
  cases callDriver external (fuel + 7) "crg.decision"
    [boolValue (driverEquals trace (.list [])), boolValue (depth > 0), .symbol "true", .symbol "true", .symbol "true"] <;> rfl

end Lynx.Shen.GeneratedShenSyntax
