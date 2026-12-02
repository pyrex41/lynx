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

end Lynx.Shen.BitstringCases
