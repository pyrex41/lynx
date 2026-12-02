import Lean
import Lynx.Shen.ConcurrentMachine

/-! Test-only JSON encoding for comparison with the separate Shen executable. -/
namespace LynxTest.ShenConcurrentOracleEncoding
open Lean Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentReference

private def array (values : List Json) : Json := Json.arr values.toArray
private def text (value : String) : Json := toJson value
private def num (value : Nat) : Json := toJson value

private def val : Value → Json
  | .atom name => array [text "atom", text name]
  | .integer value => array [text "integer", toJson value]
  | .pid id => array [text "pid", num id]
private def expr : Lynx.Shen.ConcurrentMachine.Expr → Json
  | .literal value => array [text "literal", val value]
  | .variable name => array [text "variable", text name]
private def pattern : Pattern → Json
  | .any => array [text "any"]
  | .equals value => array [text "equals", expr value]
private partial def instruction : Instruction → Json
  | .self name => array [text "self", text name]
  | .spawn name child => array [text "spawn", text name, array (child.map instruction)]
  | .builtin name operator arguments => array [text "builtin", text name, text operator, array (arguments.map expr)]
  | .send name target message => array [text "send", text name, expr target, expr message]
  | .receive name pat => array [text "receive", text name, pattern pat]
  | .returnValue value => array [text "return", expr value]
private def status : Status → Json
  | .running => text "running"
  | .done value => array [text "done", val value]
private def process (p : Process) : Json := array [text "process", num p.pid,
  array (p.env.map fun (name, value) => array [text name, val value]),
  array (p.code.map instruction),
  array (p.queue.map fun (source, message) => array [text "signal", num source, val message]),
  array (p.mailbox.map val), status p.status]
private def config (c : Config) : Json :=
  array [text "configuration", num c.nextPid, array (c.processes.map process)]
private def event : Event → Json
  | .self pid => array [text "self", num pid]
  | .spawn pid child => array [text "spawn", num pid, num child]
  | .builtin pid => array [text "builtin", num pid]
  | .send source target value => array [text "send", num source, num target, val value]
  | .receive pid value => array [text "receive", num pid, val value]
  | .handle pid source value => array [text "handle", num pid, num source, val value]
  | .exit pid value => array [text "exit", num pid, val value]
private def branch : Branch Config Event String → Json
  | .step e c => array [text "transition", event e, config c]
  | .unsupported reason => array [text "unsupported", text reason]

/-- Print exact ordered branch lists, including full next states. -/
def emit (configs : List Config) : IO Unit :=
  IO.println <| Json.compress <| array (configs.map fun c =>
    array [array ((choices c).map branch), toJson (finished c)])

end LynxTest.ShenConcurrentOracleEncoding
