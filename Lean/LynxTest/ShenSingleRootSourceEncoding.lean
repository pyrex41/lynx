import Lean
import Lynx.Shen.SingleRootSourceModel

/-! Executable test serialization for the source-shaped Lean model. The JSON
encoder is not part of its kernel-checked simulation theorem. -/
namespace LynxTest.ShenSingleRootSourceEncoding
open Lean Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootSourceModel

private def arr (xs : List Json) : Json := Json.arr xs.toArray
private def text (s : String) : Json := Json.str s
private def val : Value → Json
  | .atom s => arr [text "atom", text s]
  | .integer n => arr [text "integer", toJson n]
  | .pid n => arr [text "pid", toJson n]
private def expr : Lynx.Shen.ConcurrentMachine.Expr → Json
  | .literal v => arr [text "literal", val v]
  | .variable n => arr [text "variable", text n]
private def pattern : Pattern → Json
  | .any => arr [text "any"]
  | .equals e => arr [text "equals", expr e]
private partial def inst : Instruction → Json
  | .self n => arr [text "self", text n]
  | .spawn n child => arr [text "spawn", text n, arr (child.map inst)]
  | .builtin n op args => arr [text "builtin", text n, text op, arr (args.map expr)]
  | .send n target msg => arr [text "send", text n, expr target, expr msg]
  | .receive n p => arr [text "receive", text n, pattern p]
  | .returnValue e => arr [text "return", expr e]
private def status : Status → Json
  | .running => text "running"
  | .done v => arr [text "done", val v]
private def process (p : Process) : Json := arr [text "process", toJson p.pid,
  arr (p.env.map fun (n, v) => arr [text n, val v]), arr (p.code.map inst),
  arr (p.queue.map fun (source, message) => arr [text "signal", toJson source, val message]),
  arr (p.mailbox.map val), status p.status]
private def config (c : Config) : Json :=
  arr [text "configuration", toJson c.nextPid, arr (c.processes.map process)]
private def ev : Event → Json
  | .self p => arr [text "self", toJson p]
  | .spawn p child => arr [text "spawn", toJson p, toJson child]
  | .builtin p => arr [text "builtin", toJson p]
  | .send source target v => arr [text "send", toJson source, toJson target, val v]
  | .receive p v => arr [text "receive", toJson p, val v]
  | .handle p source v => arr [text "handle", toJson p, toJson source, val v]
  | .exit p v => arr [text "exit", toJson p, val v]

/-- Normalize source-model branches using the reference state representation. -/
def emit (states : List LocalState) : IO Unit :=
  IO.println <| Json.compress <| arr (states.map fun state =>
    arr [arr ((sourceSteps state).map fun (e, next) =>
      arr [text "transition", ev e, config (reference next)]),
      toJson (match state with | .stopped .. => true | _ => false)])

end LynxTest.ShenSingleRootSourceEncoding
