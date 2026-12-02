module

public import Lynx.Modules.Erlang.erlang.Guards
public import Lynx.Term.Bitstring.Construction

import Lynx.Term.Bitstring.Matching

namespace Lynx.Shen.BitstringCases

open Lynx Erlang.erlang

/-- The three bitstring refinements exhaust the original Erlang term domain. -/
public theorem split (value : Term) :
    («is_binary/1» value = .ok Term.true ∧ «is_bitstring/1» value = .ok Term.true) ∨
      («is_binary/1» value = .ok Term.false ∧ «is_bitstring/1» value = .ok Term.true) ∨
      («is_binary/1» value = .ok Term.false ∧ «is_bitstring/1» value = .ok Term.false) := by
  cases value <;> try simp [«is_binary/1», «is_bitstring/1»]
  case bitstring bytes last valid =>
    rcases last with ⟨last, bound⟩
    cases last <;> simp

/-- A unit-one whole segment copies any bitstring. -/
public theorem wholeBitstring (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) :
    Term.Bitstring.binarySegment (.bitstring bytes last valid) (.atom "all") 1 =
      .ok (.bitstring bytes last valid) := by
  simp [Term.Bitstring.binarySegment, Nat.mod_one]

/-- A unit-eight whole segment copies an aligned binary. -/
public theorem wholeBinary (bytes : ByteArray) :
    Term.Bitstring.binarySegment (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))
      (.atom "all") 8 = .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) :=
  Term.Bitstring.binarySegment_aligned bytes

/-- A valid scalar occupies the width selected by the three UTF-8 cuts. -/
public theorem utf8Width (scalar : Int)
    (valid : 0 ≤ scalar ∧ scalar ≤ 0x10ffff ∧ (scalar < 0xd800 ∨ 0xdfff < scalar)) :
    ∃ bits : List Bool,
      Term.Bitstring.utf8Segment (.integer scalar) = .ok (Term.Bitstring.ofBits bits) ∧
      bits.length = (if scalar.toNat < 128 then 8 else if scalar.toNat < 2048 then 16
                     else if scalar.toNat < 65536 then 24 else 32) := by
  simp only [Term.Bitstring.utf8Segment, valid]
  refine ⟨_, rfl, ?_⟩
  by_cases ascii : scalar.toNat < 128
  · simp [ascii, Term.Bitstring.integerBits_length]
  by_cases twoBytes : scalar.toNat < 2048
  · simp [ascii, twoBytes, Term.Bitstring.integerBits_length]
  by_cases threeBytes : scalar.toNat < 65536
  · simp [ascii, twoBytes, threeBytes, Term.Bitstring.integerBits_length]
  · simp [ascii, twoBytes, threeBytes, Term.Bitstring.integerBits_length]

end Lynx.Shen.BitstringCases
