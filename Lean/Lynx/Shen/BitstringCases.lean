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

/-- Bitstring evidence rules out the other concrete Erlang guard types,
whether or not the final byte is aligned. -/
public theorem disjointGuards (value : Term)
    (isBitstring : «is_bitstring/1» value = .ok Term.true) :
    [«is_atom/1» value, «is_boolean/1» value, «is_function/1» value,
      «is_list/1» value, «is_map/1» value, «is_number/1» value, «is_pid/1» value,
      «is_port/1» value, «is_reference/1» value, «is_tuple/1» value] =
      List.replicate 10 (.ok Term.false) := by
  cases value <;> first | rfl | simp [«is_bitstring/1», Term.true, Term.false] at isBitstring

/-- Ordering a binary or partial bitstring against an integer depends only
on the Erlang term categories. -/
public theorem bitstringAfterInteger (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) (integer : Int) :
    «>/2» (.bitstring bytes last valid) (.integer integer) = .ok Term.true ∧
      «>=/2» (.bitstring bytes last valid) (.integer integer) = .ok Term.true ∧
      «</2» (.bitstring bytes last valid) (.integer integer) = .ok Term.false ∧
      «=</2» (.bitstring bytes last valid) (.integer integer) = .ok Term.false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Numeric conversions raise badarg for both aligned and partial bitstrings. -/
public theorem numericConversionsBadarg (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) :
    let value := Term.bitstring bytes last valid
    [«abs/1» value, «float/1» value, «ceil/1» value, «floor/1» value,
      «round/1» value, «trunc/1» value] =
      List.replicate 6 (.error (.error (.atom "badarg"))) := by
  rfl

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

/-- Prefix size adds to the size of an arbitrary aligned tail. -/
public theorem utf8PrefixBitSize (scalar : Int) (tail : ByteArray)
    (valid : 0 ≤ scalar ∧ scalar ≤ 0x10ffff ∧ (scalar < 0xd800 ∨ 0xdfff < scalar)) :
    ((do
      let headBits ← Term.Bitstring.utf8Segment (.integer scalar)
      Term.Bitstring.append headBits (.bitstring tail 0 (Term.Bitstring.valid_aligned tail))) >>=
        «bit_size/1») = .ok (.integer ((if scalar.toNat < 128 then 8
          else if scalar.toNat < 2048 then 16 else if scalar.toNat < 65536 then 24 else 32) +
          8 * tail.size : Nat)) := by
  obtain ⟨headBits, encoded, width⟩ := utf8Width scalar valid
  rw [encoded]
  change (Term.Bitstring.append (Term.Bitstring.ofBits headBits)
    (.bitstring tail 0 (Term.Bitstring.valid_aligned tail)) >>= «bit_size/1») = _
  rw [← Term.Bitstring.ofBits_toBits_aligned tail, Term.Bitstring.append_bits]
  change «bit_size/1» (Term.Bitstring.ofBits (headBits ++ Term.Bitstring.toBits tail 0)) = _
  simp only [«bit_size/1», Term.Bitstring.ofBits, Term.Bitstring.pack_bitSize]
  rw [List.length_append, Term.Bitstring.toBits_length_aligned, width, Nat.mul_comm tail.size 8]

/-- The aligned prefix adds the same byte count for both Erlang size operations. -/
public theorem utf8PrefixByteSize (scalar : Int) (tail : ByteArray)
    (valid : 0 ≤ scalar ∧ scalar ≤ 0x10ffff ∧ (scalar < 0xd800 ∨ 0xdfff < scalar)) :
    ∃ term : Term,
      (do
        let encoded ← Term.Bitstring.utf8Segment (.integer scalar)
        Term.Bitstring.append encoded (.bitstring tail 0 (Term.Bitstring.valid_aligned tail))) =
          .ok term ∧
      let bytes := (if scalar.toNat < 128 then 1 else if scalar.toNat < 2048 then 2
                   else if scalar.toNat < 65536 then 3 else 4) + tail.size
      «byte_size/1» term = .ok (.integer (bytes : Nat)) ∧
        «size/1» term = .ok (.integer (bytes : Nat)) := by
  obtain ⟨headBits, encoded, width⟩ := utf8Width scalar valid
  let bits := headBits ++ Term.Bitstring.toBits tail 0
  refine ⟨Term.Bitstring.ofBits bits, ?_, ?_⟩
  · rw [encoded]
    change Term.Bitstring.append (Term.Bitstring.ofBits headBits)
      (.bitstring tail 0 (Term.Bitstring.valid_aligned tail)) = _
    rw [← Term.Bitstring.ofBits_toBits_aligned tail, Term.Bitstring.append_bits]
  · have length : bits.length =
        8 * ((if scalar.toNat < 128 then 1 else if scalar.toNat < 2048 then 2
              else if scalar.toNat < 65536 then 3 else 4) + tail.size) := by
      simp only [bits, List.length_append, Term.Bitstring.toBits_length_aligned, width]
      split <;> (try split) <;> (try split) <;> omega
    constructor
    · simp only [«byte_size/1», Term.Bitstring.ofBits, Term.Bitstring.pack_size, length]
      congr 2 <;> omega
    · simp only [«size/1», Term.Bitstring.ofBits, Term.Bitstring.pack_bitSize]
      rw [length]

      congr 2 <;> omega

end Lynx.Shen.BitstringCases
