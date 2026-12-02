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

/-- A cut and its complement partition all integers. Successor conversion
handles inclusive comparisons, and stronger cuts imply weaker bounds. -/
public theorem comparisonCut (value cut : Int) :
    (value < cut ∨ cut ≤ value) ∧
      (value ≤ cut ↔ value < cut + 1) ∧
      (cut < value ↔ cut + 1 ≤ value) ∧
      (∀ upper, value < cut → cut ≤ upper → value < upper) ∧
      (∀ lower, lower ≤ cut → cut ≤ value → lower ≤ value) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Adjacent inclusive lower and exclusive upper bounds determine one integer. -/
public theorem singletonInterval (value lower : Int) (lo : lower ≤ value)
    (hi : value < lower + 1) : value = lower := by omega

public theorem intervalExcludes (value candidate : Int)
    (outside : value < candidate ∨ candidate + 1 ≤ value) : value ≠ candidate := by omega

/-- Unary plus preserves every finite Erlang float. -/
public theorem unaryPlusFloat (value : Lynx.Term.FiniteFloat) :
    «+/1» (.float value) = .ok (.float value) := rfl

/-- Conversion to float preserves the input when it is already a float. -/
public theorem floatOfFloat (value : Lynx.Term.FiniteFloat) :
    «float/1» (.float value) = .ok (.float value) := rfl

/-- Absolute value preserves a nonnegative integer. -/
public theorem absNonnegative (value : Int) (nonnegative : 0 ≤ value) :
    «abs/1» (.integer value) = .ok (.integer value) := by
  simp [«abs/1», Int.natAbs_of_nonneg nonnegative]

/-- A checked cut establishes both ordering and inequality of two integers. -/
public theorem cutSeparates (left right cut : Int) (below : left < cut) (atLeast : cut ≤ right) :
    «</2» (.integer left) (.integer right) = .ok Lynx.Term.true ∧
      «=/=/2» (.integer left) (.integer right) = .ok Lynx.Term.true := by
  have ordered : left < right := by omega
  simp [ordered, Int.ne_of_lt ordered]

/-- An integer literal offset shifts the strict and non-strict cut. -/
public theorem offsetCut (value offset cut : Int) :
    (value + offset < cut ↔ value < cut - offset) ∧
      (value + offset ≥ cut ↔ value ≥ cut - offset) := by
  omega

/-- Negating an integer reverses its strict cut at the complementary boundary. -/
public theorem negationCut (value cut : Int) :
    (-value < cut ↔ 1 - cut ≤ value) ∧ (-value ≥ cut ↔ value < 1 - cut) := by
  omega

/-- Absolute value of a negative integer equals its negation. -/
public theorem absNegative (value : Int) (negative : value < 0) :
    «abs/1» (.integer value) = .ok (.integer (-value)) := by
  simp only [«abs/1»]
  rw [← Int.natAbs_neg value, Int.natAbs_of_nonneg (show 0 ≤ -value by omega)]

/-- Integer cancellation and products by zero and one preserve exact integer
results in either operand order. -/
public theorem integerUnitIdentities (value : Int) :
    «-/2» (.integer value) (.integer value) = .ok (.integer 0) ∧
      «*/2» (.integer value) (.integer 0) = .ok (.integer 0) ∧
      «*/2» (.integer 0) (.integer value) = .ok (.integer 0) ∧
      «*/2» (.integer value) (.integer 1) = .ok (.integer value) ∧
      «*/2» (.integer 1) (.integer value) = .ok (.integer value) := by
  simp

/-- Exact Erlang integer products compare identically in either operand order. -/
public theorem integerMultiplicationCommutes (left right : Int) :
    «*/2» (.integer left) (.integer right) = «*/2» (.integer right) (.integer left) := by
  simp [Int.mul_comm]

/-- An exact Erlang integer square lies above every nonpositive cut. -/
public theorem squareCut (value cut : Int) (nonpositive : cut ≤ 0) :
    ∃ square : Int, «*/2» (.integer value) (.integer value) = .ok (.integer square) ∧ cut ≤ square := by
  refine ⟨value * value, by simp, Int.le_trans nonpositive ?_⟩
  by_cases sign : 0 ≤ value
  · exact Int.mul_nonneg sign sign
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- A nonzero Erlang integer has an integer square at least one. -/
public theorem squarePositiveCut (value : Int) (nonzero : value < 0 ∨ 1 ≤ value) :
    ∃ square : Int, «*/2» (.integer value) (.integer value) = .ok (.integer square) ∧ 1 ≤ square := by
  refine ⟨value * value, by simp, ?_⟩
  have positive : 0 < value * value := by
    rcases nonzero with negative | positive
    · exact Int.mul_pos_of_neg_of_neg negative negative
    · exact Int.mul_pos (by omega) (by omega)
  omega

/-- Two strictly same-sign Erlang integers have product at least one.
Two nonnegative integers have nonnegative product. -/
public theorem productSameSignCut (left right cut : Int)
    (lower : (cut ≤ 1 ∧ ((left < 0 ∧ right < 0) ∨ (1 ≤ left ∧ 1 ≤ right))) ∨
             (cut ≤ 0 ∧ 0 ≤ left ∧ 0 ≤ right)) :
    ∃ product : Int, «*/2» (.integer left) (.integer right) = .ok (.integer product) ∧ cut ≤ product := by
  refine ⟨left * right, by simp, ?_⟩
  rcases lower with ⟨bound, ⟨leftSign, rightSign⟩ | ⟨leftSign, rightSign⟩⟩ |
    ⟨bound, leftSign, rightSign⟩
  · have := Int.mul_pos_of_neg_of_neg leftSign rightSign
    omega
  · have : 0 < left * right := Int.mul_pos (by omega) (by omega)
    omega
  · exact Int.le_trans bound (Int.mul_nonneg leftSign rightSign)

/-- Opposite factor signs give a strict upper cut on the integer product. -/
public theorem productOppositeSignCut (negative other cut : Int) (leftSign : negative < 0)
    (rightBound : (0 ≤ cut ∧ 1 ≤ other) ∨ (1 ≤ cut ∧ 0 ≤ other)) :
    ∃ product : Int, «*/2» (.integer negative) (.integer other) = .ok (.integer product) ∧
      «*/2» (.integer other) (.integer negative) = .ok (.integer product) ∧ product < cut := by
  refine ⟨negative * other, by simp, by simp [Int.mul_comm], ?_⟩
  rcases rightBound with ⟨bound, rightSign⟩ | ⟨bound, rightSign⟩
  · have : negative * other < 0 := Int.mul_neg_of_neg_of_pos leftSign (by omega)
    omega
  · have : negative * other ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) rightSign
    omega

/-- Subtracting a literal integer is addition by its negation. -/
public theorem subtractInteger (value amount : Int) :
    Erlang.erlang.«-/2» (.integer value) (.integer amount) =
      Erlang.erlang.«+/2» (.integer value) (.integer (-amount)) := by
  simp [Int.sub_eq_add_neg]

/-- Subtraction followed by addition of the same integer recovers the left operand. -/
public theorem subtractAddCancel (left right : Int) :
    (do
      let difference ← «-/2» (.integer left) (.integer right)
      «+/2» difference (.integer right)) = .ok (.integer left) := by
  simp

/-- Strong induction with explicit base coverage below the first step.
Each hypothesis gives a nonnegative index strictly smaller than the current one. -/
public theorem nonnegativeInductionFrom (predicate : Int → Prop) (firstStep : Int)
    (base : ∀ index, 0 ≤ index → index < firstStep → predicate index)
    (step : ∀ index, firstStep ≤ index →
      (∀ decrement, 0 < decrement → decrement ≤ index → predicate (index - decrement)) →
      predicate index) :
    ∀ index, 0 ≤ index → predicate index := by
  have natural (index : Nat) : predicate (index : Int) := by
    induction index using Nat.strongRecOn with
    | ind index ih =>
      by_cases before : (index : Int) < firstStep
      · exact base index (by omega) before
      · apply step (index : Int) (by omega)
        intro decrement positive within
        have remaining : 0 ≤ (index : Int) - decrement := by omega
        have smaller : ((index : Int) - decrement).toNat < index := by omega
        simpa only [Int.toNat_of_nonneg remaining] using ih _ smaller
  intro index nonnegative
  simpa only [Int.toNat_of_nonneg nonnegative] using natural index.toNat

/-- With a single base at zero, the induction step starts at one. -/
public theorem nonnegativeInduction (predicate : Int → Prop) (base : predicate 0)
    (step : ∀ index, 0 < index →
      (∀ decrement, 0 < decrement → decrement ≤ index → predicate (index - decrement)) →
      predicate index) :
    ∀ index, 0 ≤ index → predicate index := by
  apply nonnegativeInductionFrom predicate 1
  · intro index nonnegative before
    have zero : index = 0 := by omega
    simpa [zero] using base
  · intro index atLeast ih
    exact step index (by omega) ih

/-- Two checked base cases permit the recursive branch to assume index ≥ 2. -/
public theorem nonnegativeInductionFromTwo (predicate : Int → Prop)
    (zero : predicate 0) (one : predicate 1)
    (step : ∀ index, 2 ≤ index →
      (∀ decrement, 0 < decrement → decrement ≤ index → predicate (index - decrement)) →
      predicate index) :
    ∀ index, 0 ≤ index → predicate index := by
  apply nonnegativeInductionFrom predicate 2 _ step
  intro index nonnegative before
  have cases : index = 0 ∨ index = 1 := by omega
  rcases cases with rfl | rfl
  · exact zero
  · exact one

/-- Return facts established by the base and decreasing step are valid for
every nonnegative input, including when the evaluator can raise. -/
public theorem nonnegativeReturnInduction {Error Value : Type}
    (evaluate : Int → Except Error Value) (expected : Int → Value)
    (base : evaluate 0 = .ok (expected 0))
    (step : ∀ index, 0 < index → (∀ decrement, 0 < decrement → decrement ≤ index →
      evaluate (index - decrement) = .ok (expected (index - decrement))) →
      evaluate index = .ok (expected index)) :
    ∀ index, 0 ≤ index → evaluate index = .ok (expected index) :=
  nonnegativeInduction (fun index => evaluate index = .ok (expected index)) base step

/-- A checked integer divided by one is unchanged, and either unit divisor
has zero remainder. -/
public theorem unitDivisor (value : Int) :
    «div/2» (.integer value) (.integer 1) = .ok (.integer value) ∧
      «rem/2» (.integer value) (.integer 1) = .ok (.integer 0) ∧
      «rem/2» (.integer value) (.integer (-1)) = .ok (.integer 0) := by
  simp [«div/2», «rem/2»]

/-- An integer's low bit is either zero or one, in either operand order.
Both operands are still evaluated before applying this identity. -/
public theorem lowBit (n : Int) :
    ∃ bit : Int, (bit = 0 ∨ bit = 1) ∧
      «band/2» (.integer n) (.integer 1) = .ok (.integer bit) ∧
      «band/2» (.integer 1) (.integer n) = .ok (.integer bit) := by
  cases n with
  | ofNat magnitude =>
    have mask : magnitude &&& 1 = magnitude % 2 := Nat.and_two_pow_sub_one_eq_mod magnitude 1
    have bound : magnitude % 2 < 2 := Nat.mod_lt _ (by decide)
    have parity : magnitude % 2 = 0 ∨ magnitude % 2 = 1 := by omega
    rcases parity with even | odd
    · exact ⟨0, Or.inl rfl, by simp [«band/2», mask, even, Nat.and_comm 1 magnitude]⟩
    · exact ⟨1, Or.inr rfl, by simp [«band/2», mask, odd, Nat.and_comm 1 magnitude]⟩
  | negSucc magnitude =>
    have mask : 1 &&& magnitude = magnitude % 2 := by
      rw [Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod magnitude 1
    have bound : magnitude % 2 < 2 := Nat.mod_lt _ (by decide)
    have parity : magnitude % 2 = 0 ∨ magnitude % 2 = 1 := by omega
    rcases parity with even | odd
    · exact ⟨1, Or.inr rfl, by simp [«band/2», mask, even]⟩
    · exact ⟨0, Or.inl rfl, by simp [«band/2», mask, odd]⟩

end Lynx.Shen.IntegerSign
