module

public import Lynx.Shen.GeneratedReceiveSyntax

/-! The exact clause syntax of the diagnostic replay driver. Calls to the
step decoder, root dispatcher and generated decision helpers are explicit
boundaries, rather than assumed to be fully interpreted Shen. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def replayProcedure : Procedure := Id.run do
  let v := Syntax.variable; let t := Syntax.token; let l := Syntax.list; let c := Syntax.call
  let decision := c "crg.decision" [c "=" [v "Trace", l []], c ">" [v "Fuel", .number 0], t "true", t "true", t "true"]
  return ⟨"cr.replay", [⟨[v "Trace", v "State", v "Goal", v "Fuel"],
    c "cr.start-route" [decision, v "Trace", v "State", v "Goal", v "Fuel"]⟩]⟩

@[expose] public def startRouteProcedure : Procedure := Id.run do
  let v := Syntax.variable; let t := Syntax.token; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call; let w := Syntax.wildcard
  return ⟨"cr.start-route", [
    ⟨[t "terminal", l [], v "State", v "Goal", w], c "cr.finished" [v "State", v "Goal"]⟩,
    ⟨[t "fuel", p [w] w, w, w, w], l [t "rejected", t "fuel"]⟩,
    ⟨[t "continue-step", p [v "Step"] (v "More"), v "State", v "Goal", v "Fuel"],
      c "cr.next" [c "cr.step" [v "Step"], c "crg.steps" [v "State"], v "More", v "Goal", v "Fuel"]⟩,
    ⟨List.replicate 5 w, l [t "rejected", t "invalid-certificate"]⟩]⟩

@[expose] public def stepFoundProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let w := Syntax.wildcard
  return ⟨"cr.step-found?", [⟨[l [t "found", w, w]], t "true"⟩, ⟨[w], t "false"⟩]⟩

@[expose] public def nextProcedure : Procedure := Id.run do
  let v := Syntax.variable; let t := Syntax.token; let c := Syntax.call
  let decision := c "crg.decision" [t "false", t "true", c "cr.step-found?" [v "Step"], t "true", t "true"]
  return ⟨"cr.next", [⟨[v "Step", v "Steps", v "More", v "Goal", v "Fuel"],
    c "cr.step-route" [decision, v "Step", v "Steps", v "More", v "Goal", v "Fuel"]⟩]⟩

@[expose] public def stepRouteProcedure : Procedure := Id.run do
  let v := Syntax.variable; let t := Syntax.token; let l := Syntax.list; let c := Syntax.call; let w := Syntax.wildcard
  return ⟨"cr.step-route", [
    ⟨[t "continue-step", l [t "found", v "Index", v "Event"], v "Steps", v "More", v "Goal", v "Fuel"],
      c "cr.selected" [c "crg.pick" [v "Index", v "Steps"], v "Event", v "More", v "Goal", v "Fuel"]⟩,
    ⟨[t "invalid-step", w, w, w, w, w], l [t "rejected", t "invalid-step"]⟩,
    ⟨List.replicate 6 w, l [t "rejected", t "invalid-step"]⟩]⟩

@[expose] public def transitionFoundProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let w := Syntax.wildcard
  return ⟨"cr.transition-found?", [⟨[l [t "found", l [t "transition", w, w]]], t "true"⟩,
    ⟨[w], t "false"⟩]⟩

@[expose] public def eventMatchesProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let v := Syntax.variable; let w := Syntax.wildcard
  return ⟨"cr.event-matches?", [⟨[l [t "found", l [t "transition", v "Event", w]], v "Event"], t "true"⟩,
    ⟨[w, w], t "false"⟩]⟩

@[expose] public def selectedProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let c := Syntax.call
  let decision := c "crg.decision" [t "false", t "true", t "true", c "cr.transition-found?" [v "Selected"],
    c "cr.event-matches?" [v "Selected", v "Event"]]
  return ⟨"cr.selected", [⟨[v "Selected", v "Event", v "More", v "Goal", v "Fuel"],
    c "cr.selection-route" [decision, v "Selected", v "More", v "Goal", v "Fuel"]⟩]⟩

@[expose] public def selectionRouteProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list; let c := Syntax.call; let w := Syntax.wildcard
  return ⟨"cr.selection-route", [
    ⟨[t "continue-step", l [t "found", l [t "transition", w, v "Next"]], v "More", v "Goal", v "Fuel"],
      c "cr.replay" [v "More", v "Next", v "Goal", c "crg.decrement" [v "Fuel"]]⟩,
    ⟨[t "mismatch", w, w, w, w], l [t "rejected", t "transition-mismatch"]⟩,
    ⟨List.replicate 5 w, l [t "rejected", t "transition-mismatch"]⟩]⟩

@[expose] public def finishedProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list; let n := Syntax.number
  let c := Syntax.call; let w := Syntax.wildcard
  let process := l [t "process", n 0, w, w, w, w, l [t "done", l [t "atom", v "Actual"]]]
  return ⟨"cr.finished", [⟨[l [t "configuration", w, l [process]], v "Goal"],
      c "if" [c "crg.atom-goal" [v "Actual", v "Goal"], l [t "witness"],
        l [t "rejected", t "not-terminal-or-goal"]]⟩,
    ⟨[w, w], l [t "rejected", t "not-terminal-or-goal"]⟩]⟩

end Lynx.Shen.GeneratedShenSyntax
