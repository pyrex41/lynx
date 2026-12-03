module

import Lynx.Modules.Erlang.erlang.Guards

open Lynx Erlang.erlang

/-- OTP's radix digit mask is bounded for both signs, without assuming that
the value entering `band` is nonnegative. -/
theorem radixDigit (value : Int) :
    ∃ digit : Int, 0 ≤ digit ∧ digit < 16 ∧
      «band/2» (.integer value) (.integer 15) = .ok (.integer digit) := by
  cases value with
  | ofNat n =>
    refine ⟨Int.ofNat (n &&& 15), by simp [Int.ofNat_eq_natCast], ?_, by rfl⟩
    have h : n &&& 15 ≤ 15 := Nat.and_le_right
    simp only [Int.ofNat_eq_natCast]
    omega
  | negSucc n =>
    refine ⟨Int.ofNat (15 ^^^ (15 &&& n)), by simp [Int.ofNat_eq_natCast], ?_, by rfl⟩
    have h : 15 &&& n < 2 ^ 4 := by
      have bound : 15 &&& n ≤ 15 := Nat.and_le_left
      omega
    have hx : 15 ^^^ (15 &&& n) < 2 ^ 4 :=
      Nat.xor_lt_two_pow (by decide) h
    simp only [Int.ofNat_eq_natCast]
    omega

#print axioms radixDigit
