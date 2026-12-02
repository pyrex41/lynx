module
public import Lynx.Shen.ReplayTransportUtf8
public import Lynx.Shen.GeneratedObjectWitness

/-! Bridge the structural transport output to the driver's proper SValue lists.
The Shen reader and actual execution of lj.decode-json remain external. -/
namespace Lynx.Shen.ReplayTransport
open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.SingleRootReplay

mutual
  /-- Convert proper decoded list trees to the generated source model. -/
  @[expose] public def toSValue : Decoded → Option SValue
    | .symbol s => some (.symbol s)
    | .text s => some (.string s)
    | .nil => some (.list [])
    | .cons h t => do
      let h ← toSValue h
      let t ← toSValues t
      pure (.list (h :: t))
  @[expose] public def toSValues : Decoded → Option (List SValue)
    | .nil => some []
    | .cons h t => do
      let h ← toSValue h
      let t ← toSValues t
      pure (h :: t)
    | _ => none
end

@[expose] public def atomValue (s : String) : Value :=
  .array (.cons (.text "atom") (.cons (.text s) .nil))
@[expose] public def eventValue : PortableEvent → Value
  | .self => .array (.cons (.text "self") (.cons (.integer "0") .nil))
  | .send s => .array (.cons (.text "send") (.cons (.integer "0") (.cons (.integer "0") (.cons (atomValue s) .nil))))
  | .handle s => .array (.cons (.text "handle") (.cons (.integer "0") (.cons (.integer "0") (.cons (atomValue s) .nil))))
  | .receive s => .array (.cons (.text "receive") (.cons (.integer "0") (.cons (atomValue s) .nil)))
  | .exit s => .array (.cons (.text "exit") (.cons (.integer "0") (.cons (atomValue s) .nil)))
@[expose] public def indexLexeme : Nat → String
  | 0 => "0"
  | _ => "1"
@[expose] public def stepValue (index : String) (event : PortableEvent) : Value :=
  .object (.cons "index" (.integer index) (.cons "event" (eventValue event) .nil))
@[expose] public def stepValueReversed (index : String) (event : PortableEvent) : Value :=
  .object (.cons "event" (eventValue event) (.cons "index" (.integer index) .nil))

public theorem event_to_source (event : PortableEvent) :
    toSValue (expected (eventValue event)) = some (portableEventTransport event) := by
  cases event <;> rfl

public theorem step_to_source (index : Nat) (event : PortableEvent) (valid : index < 2) :
    toSValue (expected (stepValue (indexLexeme index) event)) = some (canonicalStepObject index event) := by
  cases index with
  | zero => cases event <;> rfl
  | succ n => cases n with
    | zero => cases event <;> rfl
    | succ n => omega

public theorem reversed_step_to_source (index : Nat) (event : PortableEvent) (valid : index < 2) :
    toSValue (expected (stepValueReversed (indexLexeme index) event)) =
      some (fieldObjectEncoding [("event", portableEventTransport event), ("index", portableIndexTransport index)]) := by
  cases index with
  | zero => cases event <;> rfl
  | succ n => cases n with
    | zero => cases event <;> rfl
    | succ n => omega

public theorem utf8_step_to_source (index : Nat) (event : PortableEvent) (valid : index < 2) :
    toSValue (decode String.fromUTF8Lossy (encode String.toByteArray (stepValue (indexLexeme index) event))) =
      some (canonicalStepObject index event) := by
  rw [utf8_decode_encode]
  exact step_to_source index event valid

public theorem utf8_reversed_step_to_source (index : Nat) (event : PortableEvent) (valid : index < 2) :
    toSValue (decode String.fromUTF8Lossy (encode String.toByteArray (stepValueReversed (indexLexeme index) event))) =
      some (fieldObjectEncoding [("event", portableEventTransport event), ("index", portableIndexTransport index)]) := by
  rw [utf8_decode_encode]
  exact reversed_step_to_source index event valid
end Lynx.Shen.ReplayTransport
