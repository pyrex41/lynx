module

public import Lynx.Term

namespace Lynx.Shen.ReturnListLength

open Lynx

/-- A proper Erlang list, preserving the actual terms in every cell. -/
public def encode : List Term → Term
  | [] => .nil
  | x :: xs => .cons x (encode xs)

/-- One witness ties the returned value, its length and its first element
together. `first = none` describes precisely the empty list. -/
public def Known (result : Except ε Term) (length : Nat) (first : Option Term) : Prop :=
  ∃ xs : List Term, result = .ok (encode xs) ∧ xs.length = length ∧ xs.head? = first

public theorem sound {result : Except ε Term} {length : Nat} {first : Option Term}
    (known : Known result length first) :
    ∃ xs : List Term, result = .ok (encode xs) ∧ xs.length = length ∧ xs.head? = first :=
  known

public theorem positive_iff_first {result : Except ε Term} {length : Nat} {first : Option Term}
    (known : Known result length first) : 0 < length ↔ first ≠ none := by
  obtain ⟨xs, _, rfl, rfl⟩ := known
  cases xs <;> simp

/-- Eliminating a nonempty witness yields the *same* head and tail that occur
in the actual return, and the tail has exactly the predecessor length. -/
public theorem cons {result : Except ε Term} {length : Nat} {head : Term}
    (known : Known result length (some head)) :
    ∃ tail : List Term, result = .ok (.cons head (encode tail)) ∧
      length = tail.length + 1 := by
  obtain ⟨xs, returned, size, first⟩ := known
  cases xs with
  | nil => simp at first
  | cons x tail =>
    simp only [List.head?_cons, Option.some.injEq] at first
    subst x
    exact ⟨tail, returned, by simpa using size.symm⟩

/-- A cons observed from the same result must agree with the witness, including
its tail. This also rules out mistaking an improper list for a proper one. -/
public theorem cons_agrees {result : Except ε Term} {length : Nat} {head actual tail : Term}
    (known : Known result length (some head))
    (returned : result = .ok (.cons actual tail)) :
    actual = head ∧ ∃ xs : List Term, tail = encode xs ∧ length = xs.length + 1 := by
  obtain ⟨xs, hx, size⟩ := cons known
  have eq : Term.cons actual tail = Term.cons head (encode xs) :=
    Except.ok.inj (returned.symm.trans hx)
  have parts := Term.cons.inj eq
  exact ⟨parts.1, xs, parts.2, size⟩

/-- Two witnesses of the same return cannot disagree about length or head. -/
public theorem consistent {result : Except ε Term} {n m : Nat} {a b : Option Term}
    (left : Known result n a) (right : Known result m b) : n = m ∧ a = b := by
  obtain ⟨xs, hx, hn, ha⟩ := left
  obtain ⟨ys, hy, hm, hb⟩ := right
  have injective : Function.Injective encode := by
    intro xs
    induction xs with
    | nil =>
      intro ys eq
      cases ys <;> simp [encode] at eq ⊢
    | cons x xs ih =>
      intro ys eq
      cases ys with
      | nil => simp [encode] at eq
      | cons y ys =>
        simp only [encode, Term.cons.injEq] at eq
        cases eq.1
        rw [ih eq.2]
  have same : xs = ys := injective (Except.ok.inj (hx.symm.trans hy))
  subst ys
  exact ⟨hn.symm.trans hm, ha.symm.trans hb⟩

end Lynx.Shen.ReturnListLength
