module

/-! First-order replay decision trees. This semantics concerns normalized
Boolean inputs, not the Shen parser or execution environment. -/
namespace Lynx.Shen.ReplayDecision

public inductive Test where
  | empty | fuelPositive | stepValid | branchFound | eventMatches
  deriving Repr, DecidableEq

public inductive Decision where
  | terminal | fuel | invalidStep | mismatch | continueStep
  deriving Repr, DecidableEq

public structure Inputs where
  empty : Bool
  fuelPositive : Bool
  stepValid : Bool
  branchFound : Bool
  eventMatches : Bool
  deriving Repr

public inductive Tree where
  | leaf (decision : Decision)
  | branch (test : Test) (yes no : Tree)
  deriving Repr

@[expose] public def test (input : Inputs) : Test → Bool
  | .empty => input.empty
  | .fuelPositive => input.fuelPositive
  | .stepValid => input.stepValid
  | .branchFound => input.branchFound
  | .eventMatches => input.eventMatches

@[expose] public def eval (input : Inputs) : Tree → Decision
  | .leaf result => result
  | .branch predicate yes no => if test input predicate then eval input yes else eval input no

end Lynx.Shen.ReplayDecision
