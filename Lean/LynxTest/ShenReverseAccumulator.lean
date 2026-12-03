module

public import Lynx.Modules.Erlang.lists
public import Lynx.Modules.Erlang.erlang.Guards
meta import LynxTest.ProofAudit

@[expose] public section

namespace LynxTest.ShenReverseAccumulator
open Lynx

/-- Attach a Lean list of heads to an arbitrary Erlang tail, possibly improper. -/
def onto (xs : List Term) (tail : Term) : Term :=
  xs.foldr Term.cons tail

/-- The runtime reverse accepts any accumulator, not just a proper list. -/
theorem reverse_onto (xs : List Term) (tail : Term) :
    Erlang.lists.«reverse/2» (Term.list xs) tail = .ok (onto xs.reverse tail) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    simp only [Erlang.lists.«reverse/2»]
    rw [ih]
    simp [onto, List.foldr_append]

/-- A scoped return fact after consuming a known prefix preserves the exact
    result, for arbitrary Erlang terms in the remaining input and accumulator. -/
theorem reverse_of_return (heads : List Term) (rest accumulator result : Term)
    (tailReturn : Erlang.lists.«reverse/2» rest
      (onto heads.reverse accumulator) = .ok result) :
    Erlang.lists.«reverse/2» (onto heads rest) accumulator = .ok result := by
  induction heads generalizing accumulator with
  | nil => exact tailReturn
  | cons head remaining ih =>
    change Erlang.lists.«reverse/2» (onto remaining rest) (.cons head accumulator) = .ok result
    apply ih
    simpa [onto, List.foldr_append] using tailReturn

/-- In particular this is the correspondence used locally by the zip proof. -/
theorem reverse_proper (xs acc : List Term) :
    Erlang.lists.«reverse/2» (Term.list xs) (Term.list acc) =
      .ok (Term.list (xs.reverse ++ acc)) := by
  rw [reverse_onto]
  have attach (l : List Term) : onto l (Term.list acc) = Term.list (l ++ acc) := by
    induction l with
    | nil => rfl
    | cons x rest ih => simpa [onto] using congrArg (Term.cons x) ih
  rw [attach]

/-- For proper inputs and accumulator, runtime length is the sum of lengths. -/
theorem reverse_length (xs acc : List Term) :
    Erlang.lists.«reverse/2» (Term.list xs) (Term.list acc) =
      .ok (Term.list (xs.reverse ++ acc)) ∧
    Erlang.erlang.«length/1» (Term.list (xs.reverse ++ acc)) =
      .ok (.integer (xs.length + acc.length)) := by
  refine ⟨reverse_proper xs acc, ?_⟩
  have lengthModel (l : List Term) :
      Erlang.erlang.«length/1» (Term.list l) = .ok (.integer l.length) := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [Erlang.erlang.«length/1», ih, Int.natCast_add]
  simpa using lengthModel (xs.reverse ++ acc)

/-- An existential witness can be replaced in its scoped conclusion when
    both witnesses are successful results of the same deterministic call. -/
theorem reverse_witness_eq (input accumulator known : Term) (P : Term → Prop)
    (knownReturn : Erlang.lists.«reverse/2» input accumulator = .ok known)
    (witness : ∃ value, Erlang.lists.«reverse/2» input accumulator = .ok value ∧ P value) :
    P known := by
  obtain ⟨value, returned, holds⟩ := witness
  have equal : value = known := Except.ok.inj (returned.symm.trans knownReturn)
  exact equal ▸ holds

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenReverseAccumulator

end LynxTest.ShenReverseAccumulator
