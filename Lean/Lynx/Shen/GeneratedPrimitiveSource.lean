module

public import Lynx.Shen.GeneratedDecisionSource

/-! Exact source interpretations for the decrement and atom-goal callbacks. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def decrementProcedure : Procedure := Id.run do
  let v := Syntax.variable; let n := Syntax.number; let c := Syntax.call
  return ⟨"crg.decrement", [⟨[v "N"], c "if" [c ">" [v "N", n 0], c "-" [v "N", n 1], n 0]⟩]⟩

@[expose] public def atomGoalProcedure : Procedure := Id.run do
  let v := Syntax.variable; let c := Syntax.call
  return ⟨"crg.atom-goal", [⟨[v "Actual", v "Expected"], c "=" [v "Actual", v "Expected"]⟩]⟩

@[expose] public def decrementSource : String :=
  include_str "../../../Shen/shen/single_root_replay_decrement.shen"
@[expose] public def atomGoalSource : String :=
  include_str "../../../Shen/shen/single_root_replay_atom_goal.shen"

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

public theorem decrement_source_tokens : procedureSourceMatches decrementSource decrementProcedure = true := by
  decide +kernel
public theorem atomGoal_source_tokens : procedureSourceMatches atomGoalSource atomGoalProcedure = true := by
  decide +kernel

@[expose] public def runDecrementSource (value : Int) : Option SValue :=
  if procedureSourceMatches decrementSource decrementProcedure then do
    let (body, bindings) ← chooseDriverClause decrementProcedure.clauses [.integer value]
    evalDriver (fun _ _ => none) 12 body bindings
  else none

@[expose] public def runAtomGoalSource (actual expected : String) : Option SValue :=
  if procedureSourceMatches atomGoalSource atomGoalProcedure then do
    let (body, bindings) ← chooseDriverClause atomGoalProcedure.clauses [.string actual, .string expected]
    evalDriver (fun _ _ => none) 8 body bindings
  else none

public theorem atomGoal_source_exact (actual expected : String) :
    runAtomGoalSource actual expected = some (boolValue (actual == expected)) := by
  rw [runAtomGoalSource, atomGoal_source_tokens]
  rfl

public theorem decrement_source_succ (depth : Nat) :
    runDecrementSource (Int.ofNat (depth + 1)) = some (.integer (Int.ofNat depth)) := by
  rw [runDecrementSource, decrement_source_tokens]
  simp [decrementProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
    bindDriver, lookup, evalDriver, boolValue]

/-- Source decrement clamps nonpositive integers at zero. -/
public theorem decrement_source_nonpositive (value : Int) (nonpositive : value ≤ 0) :
    runDecrementSource value = some (.integer 0) := by
  rw [runDecrementSource, decrement_source_tokens]
  simp [decrementProcedure, chooseDriverClause, matchDriverArgs, matchDriver,
    bindDriver, lookup, evalDriver, boolValue, Int.not_lt.mpr nonpositive]

/-- Install the two source-linked primitive models; all other callbacks are
forwarded to the supplied implementation. -/
@[expose] public def withSourcePrimitives (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "crg.decrement" then
    match args with
    | [.integer value] => runDecrementSource value
    | _ => none
  else if name = "crg.atom-goal" then
    match args with
    | [.string actual, .string expected] => runAtomGoalSource actual expected
    | _ => none
  else external name args

/-- The source decrement discharges the recursive witness fuel contract. -/
public theorem source_decrement_contract (external : String → List SValue → Option SValue) (depth : Nat) :
    withSourcePrimitives external "crg.decrement" [.integer (Int.ofNat (depth + 1))] =
      some (.integer (Int.ofNat depth)) := by
  simp only [withSourcePrimitives, ↓reduceIte]
  exact decrement_source_succ depth

/-- The source atom-goal check discharges a successful terminal contract. -/
public theorem source_atomGoal_contract (external : String → List SValue → Option SValue) (goal : String) :
    withSourcePrimitives external "crg.atom-goal" [.string goal, .string goal] = some (.symbol "true") := by
  simp only [withSourcePrimitives, ↓reduceIte]
  rw [atomGoal_source_exact]
  simp [boolValue]

/-- Stacking the primitive model preserves the source decision callback. -/
public theorem source_primitives_preserve_decision (external : String → List SValue → Option SValue) :
    withSourcePrimitives (withSourceDecision external) "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step") := by
  simpa [withSourcePrimitives] using source_decision_continue external

/-- Stacking the primitive and decision models preserves source pick. -/
public theorem source_primitives_preserve_pick (external : String → List SValue → Option SValue)
    (index : Nat) (values : List SValue) (value : SValue)
    (portable : index < 2) (chosen : values[index]? = some value) :
    withSourcePrimitives (withSourceDecision (withSourcePick external)) "crg.pick"
      [.integer (Int.ofNat index), .list values] =
      (values[index]?).map (fun selected => .list [.symbol "found", selected]) := by
  simpa [withSourcePrimitives] using source_decision_preserves_pick external index values value portable chosen

/-- String comparison in the source atom-goal body agrees exactly with typed
string equality, including rejection of the wrong goal. -/
public theorem atomGoal_source_typed (actual expected : String) :
    runAtomGoalSource actual expected = some (boolValue (decide (actual = expected))) := by
  rw [atomGoal_source_exact, ← Lynx.Shen.SingleRootPortableReplay.generated_atomGoal_eq]
  rfl

public theorem source_primitives_preserve_terminal (external : String → List SValue → Option SValue)
    (positive : Bool) :
    withSourcePrimitives (withSourceDecision (withSourcePick external)) "crg.decision"
      [.symbol "true", boolValue positive, .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "terminal") := by
  simpa [withSourcePrimitives] using source_decision_terminal (withSourcePick external) positive

end Lynx.Shen.GeneratedShenSyntax
