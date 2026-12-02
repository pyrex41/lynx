module

public import Lynx.Shen.GeneratedTransportWitness

/-! Exact source syntax for object field operations used by step decoding. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def entriesProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list; let w := Syntax.wildcard
  return ⟨"sd.entries", [⟨[l [t "jo", v "Entries"]], v "Entries"⟩, ⟨[w], t "invalid"⟩]⟩

@[expose] public def getListProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call; let w := Syntax.wildcard
  return ⟨"sd.get-list", [
    ⟨[v "Key", p [l [v "Key", v "Value"]] w], v "Value"⟩,
    ⟨[v "Key", p [w] (v "More")], c "sd.get-list" [v "Key", v "More"]⟩,
    ⟨[w, w], t "missing"⟩]⟩

@[expose] public def getProcedure : Procedure := Id.run do
  let v := Syntax.variable; let c := Syntax.call
  return ⟨"sd.get", [⟨[v "Object", v "Key"],
    c "sd.get-list" [v "Key", c "sd.entries" [v "Object"]]⟩]⟩

@[expose] public def keysOkProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call; let w := Syntax.wildcard
  let tail := c "sd.keys-ok" [v "More", v "Allowed", p [v "Key"] (v "Seen")]
  let predicate := c "and" [c "string?" [v "Key"],
    c "and" [c "element?" [v "Key", v "Allowed"],
      c "and" [c "not" [c "element?" [v "Key", v "Seen"]], tail]]]
  return ⟨"sd.keys-ok", [⟨[l [], w, w], t "true"⟩,
    ⟨[p [l [v "Key", w]] (v "More"), v "Allowed", v "Seen"], predicate⟩,
    ⟨[w, w, w], t "false"⟩]⟩

@[expose] public def fieldsProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let c := Syntax.call; let w := Syntax.wildcard
  return ⟨"sd.fields?", [⟨[l [t "jo", v "Entries"], v "Allowed"],
    c "sd.keys-ok" [v "Entries", v "Allowed", l []]⟩, ⟨[w, w], t "false"⟩]⟩

@[expose] public def fieldProcedures : List Procedure :=
  [entriesProcedure, getListProcedure, getProcedure, keysOkProcedure, fieldsProcedure]

end Lynx.Shen.GeneratedShenSyntax
