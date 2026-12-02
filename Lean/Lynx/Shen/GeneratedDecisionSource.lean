module

public import Lynx.Shen.GeneratedPickSource

/-! Exact loaded `crg.decision` syntax and its bounded interpretation. -/
namespace Lynx.Shen.GeneratedShenSyntax

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

@[expose] public def decisionProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let c := Syntax.call
  let branch := fun condition yes no => c "if" [v condition, yes, no]
  let tree := branch "Empty" (t "terminal")
    (branch "FuelPositive" (branch "StepValid" (branch "BranchFound"
      (branch "EventMatches" (t "continue-step") (t "mismatch")) (t "mismatch"))
      (t "invalid-step")) (t "fuel"))
  return ⟨"crg.decision", [⟨[v "Empty", v "FuelPositive", v "StepValid", v "BranchFound", v "EventMatches"], tree⟩]⟩

@[expose] public def decisionSource : String :=
  include_str "../../../Shen/shen/single_root_replay_decision.shen"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem decision_source_tokens : procedureSourceMatches decisionSource decisionProcedure = true := by
  decide +kernel

@[expose] public def decisionValue : Lynx.Shen.ReplayDecision.Decision → SValue
  | .terminal => .symbol "terminal"
  | .fuel => .symbol "fuel"
  | .invalidStep => .symbol "invalid-step"
  | .mismatch => .symbol "mismatch"
  | .continueStep => .symbol "continue-step"

/-- Interpret the loaded ordered clause over normalized Boolean arguments. -/
@[expose] public def runDecisionSource (input : Lynx.Shen.ReplayDecision.Inputs) : Option SValue :=
  if procedureSourceMatches decisionSource decisionProcedure then do
    let (body, bindings) ← chooseDriverClause decisionProcedure.clauses
      [boolValue input.empty, boolValue input.fuelPositive, boolValue input.stepValid,
        boolValue input.branchFound, boolValue input.eventMatches]
    evalDriver (fun _ _ => none) 20 body bindings
  else none

/-- The source interpretation and the shared typed decision tree agree for
all 32 Boolean input combinations. -/
public theorem decision_source_exact (empty fuelPositive stepValid branchFound eventMatches : Bool) :
    runDecisionSource ⟨empty, fuelPositive, stepValid, branchFound, eventMatches⟩ =
      some (decisionValue (Lynx.Shen.SingleRootReplayGenerated.decision
        ⟨empty, fuelPositive, stepValid, branchFound, eventMatches⟩)) := by
  rw [runDecisionSource, decision_source_tokens]
  cases empty <;> cases fuelPositive <;> cases stepValid <;> cases branchFound <;> cases eventMatches <;> rfl

@[expose] public def decodeDriverBool : SValue → Option Bool
  | .symbol "true" => some true
  | .symbol "false" => some false
  | _ => none

/-- Install the source-linked decision model at the callback boundary. -/
@[expose] public def withSourceDecision (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "crg.decision" then
    match args with
    | [empty, fuelPositive, stepValid, branchFound, eventMatches] => do
      let empty ← decodeDriverBool empty
      let fuelPositive ← decodeDriverBool fuelPositive
      let stepValid ← decodeDriverBool stepValid
      let branchFound ← decodeDriverBool branchFound
      let eventMatches ← decodeDriverBool eventMatches
      runDecisionSource ⟨empty, fuelPositive, stepValid, branchFound, eventMatches⟩
    | _ => none
  else external name args

/-- The source model discharges the successful-step decision contract. -/
public theorem source_decision_continue (external : String → List SValue → Option SValue) :
    withSourceDecision external "crg.decision"
      [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "continue-step") := by
  simp only [withSourceDecision, ↓reduceIte, decodeDriverBool]
  change runDecisionSource ⟨false, true, true, true, true⟩ = _
  rw [decision_source_exact]
  rfl

/-- Empty traces take the terminal branch irrespective of remaining fuel. -/
public theorem source_decision_terminal (external : String → List SValue → Option SValue) (positive : Bool) :
    withSourceDecision external "crg.decision"
      [.symbol "true", boolValue positive, .symbol "true", .symbol "true", .symbol "true"] =
      some (.symbol "terminal") := by
  cases positive with
  | false =>
    simp only [boolValue, withSourceDecision, ↓reduceIte, decodeDriverBool]
    change runDecisionSource ⟨true, false, true, true, true⟩ = _
    rw [decision_source_exact]
    rfl
  | true =>
    simp only [boolValue, withSourceDecision, ↓reduceIte, decodeDriverBool]
    change runDecisionSource ⟨true, true, true, true, true⟩ = _
    rw [decision_source_exact]
    rfl

/-- Installing decision on top of pick preserves the proved pick contract. -/
public theorem source_decision_preserves_pick (external : String → List SValue → Option SValue)
    (index : Nat) (values : List SValue) (value : SValue)
    (portable : index < 2) (chosen : values[index]? = some value) :
    withSourceDecision (withSourcePick external) "crg.pick" [.integer (Int.ofNat index), .list values] =
      (values[index]?).map (fun selected => .list [.symbol "found", selected]) := by
  simpa [withSourceDecision] using source_pick_discharges external index values value portable chosen

end Lynx.Shen.GeneratedShenSyntax
