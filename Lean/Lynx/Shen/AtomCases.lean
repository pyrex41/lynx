module

public import Lynx.Term

namespace Lynx.Shen.AtomCases

/-- The equality branches for one atom cover every term. Only that atom can
match the named literal. -/
public theorem split (value : Term) (atom : String) :
    value = .atom atom ∨
      (value ≠ .atom atom ∧ Term.compareExact (Term.fuel value (.atom atom)) value (.atom atom) ≠ .eq) := by
  by_cases equal : value = .atom atom
  · exact Or.inl equal
  · exact Or.inr ⟨equal, fun order => equal ((Term.compareExact_eq_atom value atom).mp order)⟩

end Lynx.Shen.AtomCases
