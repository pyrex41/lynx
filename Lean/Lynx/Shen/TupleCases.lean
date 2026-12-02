module

public import Lynx.Term.DataTypes

namespace Lynx.Shen.TupleCases

/-- A tuple split binds every field of the chosen arity. The complement
includes tuples of other arities and non-tuples. -/
public theorem split (value : Term) (arity : Nat) :
    (∃ fields : Array Term, fields.size = arity ∧ value = .tuple fields) ∨
      (∀ fields : Array Term, fields.size = arity → value ≠ .tuple fields) := by
  cases value <;> try simp
  case tuple fields =>
    by_cases size : fields.size = arity
    · exact Or.inl size
    · exact Or.inr fun _ arityEq equal => size ((congrArg Array.size equal).trans arityEq)

end Lynx.Shen.TupleCases
