module

public import Lynx.Modules.Erlang.erlang.Guards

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
    cases last <;> simp [«is_binary/1»]

end Lynx.Shen.BitstringCases
