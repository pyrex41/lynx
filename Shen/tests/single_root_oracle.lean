import Lean
import Lynx.Shen.SingleRootJson

/-! Executable finite comparator, not a proof about Shen or JSON transport. -/
open Lean Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference
open Lynx.Shen.SingleRootJson

private def arr (values : List Json) : Json := Json.arr values.toArray
private def text (value : String) : Json := Json.str value
private def val : Value → Json
  | .atom name => arr [text "atom", text name]
  | .integer value => arr [text "integer", toJson value]
  | .pid id => arr [text "pid", toJson id]
private def expr : Lynx.Shen.ConcurrentMachine.Expr → Json
  | .literal value => arr [text "literal", val value]
  | .variable name => arr [text "variable", text name]
private def pattern : Pattern → Json
  | .any => arr [text "any"]
  | .equals value => arr [text "equals", expr value]
private partial def inst : Instruction → Json
  | .self name => arr [text "self", text name]
  | .send name target message => arr [text "send", text name, expr target, expr message]
  | .receive name pat => arr [text "receive", text name, pattern pat]
  | .returnValue value => arr [text "return", expr value]
  | _ => text "outside-fragment"

private def summary (outcomes : List (Outcome Config Event String)) : Json := Id.run do
  let mut done := 0
  let mut dead := 0
  let mut cut := 0
  let mut blocked := 0
  let mut values : List Value := []
  for outcome in outcomes do
    match outcome with
    | .terminal config _ =>
      done := done + 1
      if let [{status := .done value, ..}] := config.processes then
        if !values.contains value then values := value :: values
    | .deadlock .. => dead := dead + 1
    | .cutoff .. => cut := cut + 1
    | .blocked .. => blocked := blocked + 1
  return arr [text "summary", toJson done, toJson dead, toJson cut, toJson blocked, arr (values.map val)]

private def probe (request : Json) (fuel : Nat) : Json :=
  match decode request "Erlang.lynx_self_roundtrip" "run" with
  | none => text "unsupported"
  | some (_, code) =>
    let start : Config := ⟨1, [⟨0, [], code, [], [], .running⟩]⟩
    arr [text "ok", arr (code.map inst), summary (explore oracle fuel start [])]

def main (args : List String) : IO UInt32 := do
  match args with
  | [file, fuelText] =>
    let input ← IO.FS.readFile file
    match Json.parse input, fuelText.toNat? with
    | .ok (.arr requests), some fuel =>
      IO.println (Json.compress <| Json.arr <| requests.map (fun request => probe request fuel))
      return 0
    | _, _ =>
      IO.eprintln "invalid audit input"
      return 1
  | _ =>
    IO.eprintln "usage: single_root_oracle.lean requests.json fuel"
    return 1
