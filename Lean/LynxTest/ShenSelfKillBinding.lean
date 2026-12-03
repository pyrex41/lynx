module

public import LynxTest.ShenGeneratedSelfKill
public import Lean
meta import LynxTest.ProofAudit

/-!
An isolated *whitelist experiment*, not a production decoder or admission path.
It deliberately compares the complete captured request, including the table,
helper definitions, theorem modes, options and proof metadata. Only `span`
fields are ignored. In particular it does not silently discard unknown keys.

The selection theorem below says what this whitelist returns, not that the
general Core-to-Lean translator implements this whitelist. That remaining
correspondence is necessary before using the result for admission.
-/

@[expose] public section

namespace LynxTest.ShenSelfKillBinding

open Lean

/-- Only source positions are ignored. Array and object contents otherwise
remain exact, including unknown fields and the ordering of arrays. -/
partial def normalize : Json → Json
  | .arr xs => .arr (xs.map normalize)
  | .obj fields =>
      Json.mkObj <| fields.toList.filterMap fun (key, value) =>
        if key == "span" then none else some (key, normalize value)
  | value => value

/-- The captured request is an input to this experiment, not an independently
proved translation of the definitions in `ShenGeneratedSelfKill`. -/
def captured : Except String Json :=
  Json.parse (include_str "../../Shen/tests/fixtures/self_kill_original_request.json")

def matchesCapture (input : Json) : Bool :=
  match captured with
  | .error _ => false
  | .ok reference => normalize input == normalize reference

structure FrozenProgram where
  program : Lynx.Dispatcher → Lynx.Result Lynx.Term
  table : Lynx.Term.FunTable
  depth : Nat
  fuel : Nat
  expected : Lynx.Term

/-- These are exactly the definitions used by the independently audited
all-runs theorem; no witness-mode statement is selected here. -/
def frozen : FrozenProgram :=
  ⟨ShenGeneratedSelfKill.«self_kill_is_final:ensures/0»,
    ShenGeneratedSelfKill.fun_table, 2, 64, .atom "true"⟩

def decode (input : Json) : Option FrozenProgram :=
  if matchesCapture input then some frozen else none

/-- Any data accepted by this experimental selector denotes precisely the
frozen program, table, depth, fuel and expected result. -/
theorem decoded_eq_frozen (input : Json) (program : FrozenProgram)
    (accepted : decode input = some program) : program = frozen := by
  simp only [decode] at accepted
  split at accepted <;> simp_all

theorem decoded_all_runs (input : Json) (program : FrozenProgram)
    (accepted : decode input = some program) :
    Lynx.concurrent (Lynx.apply program.program program.table program.depth)
      (.ok program.expected) := by
  have h := decoded_eq_frozen input program accepted
  subst program
  exact ShenGeneratedSelfKill.self_kill_is_final

theorem decoded_checked (input : Json) (program : FrozenProgram)
    (accepted : decode input = some program) :
    Lynx.Concurrent.Checked (Lynx.Outcome.isTrue ·.outcome) program.fuel
      (Lynx.apply program.program program.table program.depth) := by
  have h := decoded_eq_frozen input program accepted
  subst program
  exact ShenGeneratedSelfKill.self_kill_checked

/-- Generate changes to every retained field: removal, key change, and
recursive changes to its value. Arrays also have each element removed or
changed; primitive values are replaced by a different JSON type. -/
private partial def mutations (value : Json) : List Json :=
  let replace := if value == .null then Json.bool true else Json.null
  replace :: match value with
  | .arr xs =>
      xs.toList.zipIdx.flatMap fun (element, index) =>
        let before := xs.toList.take index
        let after := xs.toList.drop (index + 1)
        .arr (before ++ after).toArray ::
          (mutations element).map fun changed =>
            .arr (before ++ changed :: after).toArray
  | .obj fields =>
      let entries := fields.toList
      let added := Json.mkObj (("__mutation_extra__", .null) :: entries)
      added :: entries.zipIdx.flatMap fun ((key, element), index) =>
        let before := entries.take index
        let after := entries.drop (index + 1)
        let omitted := Json.mkObj (before ++ after)
        let renamed := Json.mkObj (before ++ (("__mutation_key__" ++ key, element) :: after))
        omitted :: renamed ::
          (mutations element).map fun changed =>
            Json.mkObj (before ++ ((key, changed) :: after))
  | _ => []

/-- Replace source locations without changing any program data. -/
private partial def changeSpans : Json → Json
  | .arr xs => .arr (xs.map changeSpans)
  | .obj fields =>
      Json.mkObj <| fields.toList.map fun (key, value) =>
        (key, if key == "span" then .arr #[.num 12345] else changeSpans value)
  | value => value

#eval do
  let .ok request := captured | throw <| IO.userError "capture did not parse"
  unless matchesCapture request do
    throw <| IO.userError "captured request rejected"
  unless matchesCapture (changeSpans request) do
    throw <| IO.userError "span-only changes rejected"
  let candidates := mutations (normalize request)
  for candidate in candidates do
    if matchesCapture candidate then
      throw <| IO.userError "retained-field mutation accepted"
  IO.println s!"Rejected {candidates.length} retained-field mutations; span changes accepted"

end LynxTest.ShenSelfKillBinding

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillBinding
