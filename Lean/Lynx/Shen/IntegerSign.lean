module

public import Lynx.Modules.Erlang.erlang.Guards

namespace Lynx.Shen.IntegerSign

open Erlang.erlang

/-- The two refinements admitted after the checker establishes an integer. -/
public inductive Case where
  | negative
  | nonnegative

@[expose] public def Case.holds : Case → Int → Prop
  | .negative, value => value < 0
  | .nonnegative, value => 0 ≤ value

@[expose] public def Case.negativeResult : Case → Lynx.Term
  | .negative => Lynx.Term.true
  | .nonnegative => Lynx.Term.false

@[expose] public def Case.nonnegativeResult : Case → Lynx.Term
  | .negative => Lynx.Term.false
  | .nonnegative => Lynx.Term.true

/-- The integer branches cover every value admitted by the parent check. -/
public theorem split {goal : Int → Prop}
    (negative : ∀ n, Case.negative.holds n → goal n)
    (nonnegative : ∀ n, Case.nonnegative.holds n → goal n) (n : Int) : goal n := by
  by_cases h : n < 0
  · exact negative n h
  · exact nonnegative n (by show 0 ≤ n; omega)

/-- The tag determines only these four oriented comparisons against zero. -/
public theorem compareZero (sign : Case) (n : Int) (h : sign.holds n) :
    «</2» (.integer n) (.integer 0) = .ok sign.negativeResult ∧
    «>/2» (.integer 0) (.integer n) = .ok sign.negativeResult ∧
    «>=/2» (.integer n) (.integer 0) = .ok sign.nonnegativeResult ∧
    «=</2» (.integer 0) (.integer n) = .ok sign.nonnegativeResult := by
  cases sign with
  | negative =>
    have negative : n < 0 := h
    have notNonnegative : ¬ 0 ≤ n := by omega
    simp [Case.negativeResult, Case.nonnegativeResult, negative, notNonnegative]
  | nonnegative =>
    have nonnegative : 0 ≤ n := h
    have notNegative : ¬ n < 0 := by omega
    simp [Case.negativeResult, Case.nonnegativeResult, nonnegative, notNegative]

/-- With a zero divisor, both operations return the same exception regardless
of the other argument. Evaluation of that argument precedes the call. -/
public theorem zeroDivisor (value : Lynx.Term) :
    «div/2» value (.integer 0) = .error (.error (.atom "badarith")) ∧
    «rem/2» value (.integer 0) = .error (.error (.atom "badarith")) := by
  cases value <;> exact ⟨rfl, rfl⟩

end Lynx.Shen.IntegerSign
