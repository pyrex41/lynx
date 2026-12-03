import Lynx.Shen.ScopedReturnFacts
import LynxTest.ProofAudit

namespace LynxTest.ShenPureReturnUniqueness

open Lynx Lynx.Shen.ScopedReturnFacts

/-! Design only: a pure-return uniqueness rule is justified by the *same*
deterministic computation, not merely by similarly named calls. The scope
premise is lexical availability, not a claim that facts escape their branch.
No rule here changes Shen's evaluator or proof syntax. -/

/-- A phase identifies the pure computation at the point it is observed. A
stateful operation requires its state to be included in this key, or a separate
determinism theorem; these rules do not assume effectful calls are pure. -/
structure Site where
  call : Call
  phase : Nat

/-- Only facts explicitly available at this site in this scope may be used. -/
def Available (scope : List Site) (site : Site) : Prop := site ∈ scope

/-- Both equalities refer to the very same successful `Except` computation.
Exceptions yield no return witness. -/
theorem pure_return_unique {ε α : Type} (result : Except ε α) {x y : α}
    (left : result = .ok x) (right : result = .ok y) : x = y :=
  Except.ok.inj (left.symm.trans right)

/-- Exact helper, full argument list, effect phase, and usable scope are all
fixed by `site`; the evaluator is a deterministic pure function of that key. -/
theorem scoped_return_unique {ε α : Type} (evaluate : Site → Except ε α)
    (scope : List Site) (site : Site) (_usable : Available scope site)
    {x y : α} (left : evaluate site = .ok x) (right : evaluate site = .ok y) :
    x = y := by
  exact pure_return_unique (evaluate site) left right

/-- Multiple observations are tied to one actual returned witness. They cannot
be combined merely because each is separately satisfiable for some value. -/
def Observed {ε α : Type} (result : Except ε α) (p : α → Prop) : Prop :=
  ∃ value, result = .ok value ∧ p value

theorem combine_observations {ε α : Type} {result : Except ε α}
    {p q : α → Prop} (hp : Observed result p) (hq : Observed result q) :
    Observed result (fun value => p value ∧ q value) := by
  obtain ⟨x, hx, px⟩ := hp
  obtain ⟨y, hy, qy⟩ := hq
  have same : x = y := pure_return_unique result hx hy
  subst y
  exact ⟨x, hx, px, qy⟩

/-- Any family of observations may be recovered on an already established
return witness, including the empty family. -/
theorem observations_on_return {ε α ι : Type} {result : Except ε α}
    {value : α} (returned : result = .ok value) (pred : ι → α → Prop)
    (observations : ∀ i, Observed result (pred i)) : ∀ i, pred i value := by
  intro i
  obtain ⟨other, h, property⟩ := observations i
  have same : other = value := pure_return_unique result h returned
  simpa only [same] using property

/-- The rule does not merge independent computations or different phases. -/
example : Observed (.ok 0 : Except String Nat) (· = 0) ∧
    Observed (.ok 1 : Except String Nat) (· = 1) ∧
    ¬ ∃ n : Nat, n = 0 ∧ n = 1 := by
  simp [Observed]

private def mapAB : Term :=
  .map [(.atom "a", .integer 1), (.atom "b", .integer 2)]

private def mapBA : Term :=
  .map [(.atom "b", .integer 2), (.atom "a", .integer 1)]

/-- Same entries in a different order are different exact call keys. -/
example : structuralCallMatcher
    ⟨"sample", "raw", [mapAB]⟩ ⟨"sample", "raw", [mapBA]⟩ = false := by
  decide

/-- An order-sensitive pure helper can observe this representation. Thus even
when another relation regards maps as equivalent, uniqueness cannot transport
the return without a separate congruence proof for that helper. -/
private def rawEntries : Term → Except String (List (Term × Term))
  | .map entries => .ok entries
  | _ => .error "not a map"

example : rawEntries mapAB ≠ rawEntries mapBA := by
  simp [rawEntries, mapAB, mapBA]

/-- Generalization across non-identical keys is safe only with an explicit
semantic congruence premise for the relevant evaluator. -/
theorem unique_of_congruent {κ ε α : Type} (evaluate : κ → Except ε α)
    {a b : κ} (congruent : evaluate a = evaluate b) {x y : α}
    (left : evaluate a = .ok x) (right : evaluate b = .ok y) : x = y :=
  pure_return_unique (evaluate a) left (congruent.trans right)

end LynxTest.ShenPureReturnUniqueness

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenPureReturnUniqueness
