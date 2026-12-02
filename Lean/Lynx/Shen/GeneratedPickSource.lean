module

public import Lynx.Shen.GeneratedDriverWitness
public import Lynx.Shen.SingleRootPortableReplay

/-! Exact loaded `crg.pick` syntax and its bounded clause interpretation. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def pickProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let w := Syntax.wildcard
  return ⟨"crg.pick", [
    ⟨[.number 0, p [v "Item"] w], l [t "found", v "Item"]⟩,
    ⟨[.number 1, p [w, v "Item"] w], l [t "found", v "Item"]⟩,
    ⟨[w, w], t "missing"⟩]⟩

@[expose] public def pickSource : String :=
  include_str "../../../Shen/shen/single_root_replay_pick.shen"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem pick_source_tokens : procedureSourceMatches pickSource pickProcedure = true := by
  decide +kernel

/-- Interpret the actual ordered source clauses. Unknown bodies block. -/
@[expose] public def runPickSource (index : Nat) (values : List SValue) : Option SValue :=
  if procedureSourceMatches pickSource pickProcedure then do
    let (body, bindings) ← chooseDriverClause pickProcedure.clauses [.integer (Int.ofNat index), .list values]
    evalDriver (fun _ _ => none) 10 body bindings
  else none

/-- For all indices and input lists the loaded pick body agrees with the
shared typed pick operation, including short-list and unsupported-index cases. -/
public theorem pick_source_exact (index : Nat) (values : List SValue) :
    runPickSource index values = some (match Lynx.Shen.SingleRootReplayGenerated.pick index values with
      | none => .symbol "missing"
      | some value => .list [.symbol "found", value]) := by
  rw [runPickSource, pick_source_tokens]
  cases index with
  | zero =>
    cases values with
    | nil => rfl
    | cons value rest => rfl
  | succ index =>
    cases index with
    | zero =>
      cases values with
      | nil => rfl
      | cons first rest => cases rest <;> rfl
    | succ index =>
      cases values <;> rfl

/-- A valid portable index selects the same position as the typed transition
list; no-match returns the actual `missing` source value. -/
public theorem pick_source_get (index : Nat) (values : List SValue) (portable : index < 2) :
    runPickSource index values = some (match values[index]? with
      | none => .symbol "missing"
      | some value => .list [.symbol "found", value]) := by
  rw [pick_source_exact, Lynx.Shen.SingleRootPortableReplay.generated_pick_eq]
  simp [portable]

/-- Substitute the source-linked pick interpreter at the driver's external
callback boundary; unsupported inputs return the source fallback. -/
@[expose] public def withSourcePick (external : String → List SValue → Option SValue)
    (name : String) (args : List SValue) : Option SValue :=
  if name = "crg.pick" then
    match args with
    | [.integer 0, .list values] => runPickSource 0 values
    | [.integer 1, .list values] => runPickSource 1 values
    | _ => some (.symbol "missing")
  else external name args

/-- A successful typed choice automatically discharges the driver's pick
callback contract when the source-linked pick interpreter is installed. -/
public theorem source_pick_discharges (external : String → List SValue → Option SValue)
    (index : Nat) (values : List SValue) (value : SValue)
    (portable : index < 2) (chosen : values[index]? = some value) :
    withSourcePick external "crg.pick" [.integer (Int.ofNat index), .list values] =
      (values[index]?).map (fun selected => .list [.symbol "found", selected]) := by
  cases index with
  | zero => simpa [withSourcePick, chosen] using pick_source_get 0 values portable
  | succ index =>
    cases index with
    | zero => simpa [withSourcePick, chosen] using pick_source_get 1 values portable
    | succ index => omega

end Lynx.Shen.GeneratedShenSyntax
