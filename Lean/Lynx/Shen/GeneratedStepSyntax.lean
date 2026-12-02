module

public import Lynx.Shen.GeneratedCallbackWitness

/-! Exact first-order syntax for the portable step decoder. Quoted literals are
represented by their source spelling and interpreted by the restricted step
matcher. Object field validation and lookup are explicit callback boundaries. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def quoted (text : String) : Syntax := .token ("\"" ++ text ++ "\"")

@[expose] public def eventProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list; let n := Syntax.number
  let c := Syntax.call; let w := Syntax.wildcard
  let zero := l [t "ji", quoted "0"]
  let atom := l [quoted "atom", v "Name"]
  let nameGuard := fun result => c "if" [c "string?" [v "Name"], l [t "found", result], t "invalid"]
  return ⟨"cr.event", [
    ⟨[l [t "ja", l [quoted "self", zero]]], l [t "found", l [t "self", n 0]]⟩,
    ⟨[l [t "ja", l [quoted "send", zero, zero, l [t "ja", atom]]]],
      nameGuard (l [t "send", n 0, n 0, l [t "atom", v "Name"]])⟩,
    ⟨[l [t "ja", l [quoted "handle", zero, zero, l [t "ja", atom]]]],
      nameGuard (l [t "handle", n 0, n 0, l [t "atom", v "Name"]])⟩,
    ⟨[l [t "ja", l [quoted "receive", zero, l [t "ja", atom]]]],
      nameGuard (l [t "receive", n 0, l [t "atom", v "Name"]])⟩,
    ⟨[l [t "ja", l [quoted "exit", zero, l [t "ja", atom]]]],
      nameGuard (l [t "exit", n 0, l [t "atom", v "Name"]])⟩,
    ⟨[w], t "invalid"⟩]⟩

@[expose] public def indexProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let n := Syntax.number; let w := Syntax.wildcard
  return ⟨"cr.index", [⟨[l [t "ji", quoted "0"]], l [t "found", n 0]⟩,
    ⟨[l [t "ji", quoted "1"]], l [t "found", n 1]⟩, ⟨[w], t "invalid"⟩]⟩

@[expose] public def stepValuesProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let v := Syntax.variable; let w := Syntax.wildcard
  return ⟨"cr.step-values", [⟨[l [t "found", v "Index"], l [t "found", v "Event"]],
    l [t "found", v "Index", v "Event"]⟩, ⟨[w, w], t "invalid"⟩]⟩

@[expose] public def stepProcedure : Procedure := Id.run do
  let t := Syntax.token; let l := Syntax.list; let v := Syntax.variable; let c := Syntax.call
  let get := fun key => c "sd.get" [v "Node", quoted key]
  return ⟨"cr.step", [⟨[v "Node"], c "if" [c "sd.fields?" [v "Node", l [quoted "index", quoted "event"]],
    c "cr.step-values" [c "cr.index" [get "index"], c "cr.event" [get "event"]], t "invalid"]⟩]⟩

@[expose] public def stepProcedures : List Procedure :=
  [eventProcedure, indexProcedure, stepValuesProcedure, stepProcedure]

end Lynx.Shen.GeneratedShenSyntax
