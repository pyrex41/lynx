module

public import Lynx.Shen.GeneratedShenSyntax

/-! Exact comparison for the event grammar accepted by `cr.event`. -/
namespace Lynx.Shen.GeneratedShenSyntax

public inductive PortableEvent where
  | self
  | send (atom : String)
  | handle (atom : String)
  | receive (atom : String)
  | exit (atom : String)
  deriving DecidableEq, Repr

@[expose] public def portableEventEncoding : PortableEvent → SValue
  | .self => .list [.symbol "self", .integer 0]
  | .send atom => .list [.symbol "send", .integer 0, .integer 0, .list [.symbol "atom", .string atom]]
  | .handle atom => .list [.symbol "handle", .integer 0, .integer 0, .list [.symbol "atom", .string atom]]
  | .receive atom => .list [.symbol "receive", .integer 0, .list [.symbol "atom", .string atom]]
  | .exit atom => .list [.symbol "exit", .integer 0, .list [.symbol "atom", .string atom]]

@[expose] public def portableEventMeaning : PortableEvent → Lynx.Shen.ConcurrentMachine.Event
  | .self => .self 0
  | .send atom => .send 0 0 (.atom atom)
  | .handle atom => .handle 0 0 (.atom atom)
  | .receive atom => .receive 0 (.atom atom)
  | .exit atom => .exit 0 (.atom atom)

public theorem portableEventMeaning_injective (left right : PortableEvent) :
    portableEventMeaning left = portableEventMeaning right ↔ left = right := by
  cases left <;> cases right <;> simp [portableEventMeaning]

/-- Only the portable event grammar is compared; other inputs are rejected. -/
@[expose] public def samePortableEvent : SValue → SValue → Bool
  | .list [.symbol "self", .integer 0], .list [.symbol "self", .integer 0] => true
  | .list [.symbol "send", .integer 0, .integer 0, .list [.symbol "atom", .string a]],
    .list [.symbol "send", .integer 0, .integer 0, .list [.symbol "atom", .string b]] => a == b
  | .list [.symbol "handle", .integer 0, .integer 0, .list [.symbol "atom", .string a]],
    .list [.symbol "handle", .integer 0, .integer 0, .list [.symbol "atom", .string b]] => a == b
  | .list [.symbol "receive", .integer 0, .list [.symbol "atom", .string a]],
    .list [.symbol "receive", .integer 0, .list [.symbol "atom", .string b]] => a == b
  | .list [.symbol "exit", .integer 0, .list [.symbol "atom", .string a]],
    .list [.symbol "exit", .integer 0, .list [.symbol "atom", .string b]] => a == b
  | _, _ => false

/-- On every pair of portable typed events, encoded comparison is exactly
structural event equality. -/
public theorem samePortableEvent_exact (left right : PortableEvent) :
    samePortableEvent (portableEventEncoding left) (portableEventEncoding right) = decide (left = right) := by
  cases left <;> cases right <;> simp [samePortableEvent, portableEventEncoding]
  all_goals
    rename_i a b
    by_cases h : a = b <;> simp [h]

public theorem samePortableEvent_typed (left right : PortableEvent) :
    samePortableEvent (portableEventEncoding left) (portableEventEncoding right) =
      decide (portableEventMeaning left = portableEventMeaning right) := by
  rw [samePortableEvent_exact]
  congr 1
  exact propext (portableEventMeaning_injective left right).symm

end Lynx.Shen.GeneratedShenSyntax
