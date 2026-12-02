module

public import Lynx.Shen.GeneratedClosedWitness

/-! Reverse correspondence for the source-linked model. This does not prove
Shen/JIT execution or JSON-byte parsing and does not enable admission. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- A selected encoded position came from a typed branch at the same index. -/
public theorem encodeMany_get_inv (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) (values : List SValue)
    (index : Nat) (encoded : SValue)
    (h : encodeMany code branches = some values) (selected : values[index]? = some encoded) :
    ∃ branch, branches[index]? = some branch ∧ encodeOne code branch = some encoded := by
  induction branches generalizing values index with
  | nil =>
    simp [encodeMany] at h
    simp [h] at selected
  | cons head rest ih =>
    have h' : (do
        let value ← encodeOne code head
        let remaining ← encodeMany code rest
        pure (value :: remaining)) = some values := by
      simpa [encodeMany] using h
    cases hv : encodeOne code head with
    | none => simp [hv] at h'
    | some value =>
      cases hr : encodeMany code rest with
      | none => simp [hv, hr] at h'
      | some remaining =>
        simp [hv, hr] at h'
        subst values
        cases index with
        | zero =>
          simp at selected
          subst encoded
          exact ⟨head, rfl, hv⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at selected ⊢
          exact ih remaining index hr selected

/-- A chosen source-dispatch output reflects a typed root-program choice at
the same index; no typed choice is supplied as a premise. -/
public theorem dispatch_choice_reflects (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (values : List SValue) (encoded : SValue)
    (dispatch : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list values))
    (selected : values[index]? = some encoded) :
    ∃ branch, (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? = some branch ∧
      encodeOne codeEncoding branch = some encoded := by
  have h := composed_steps env code valid queue mailbox
  rw [dispatch] at h
  cases hv : encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) with
  | none => simp [hv] at h
  | some encodedValues =>
    simp [hv] at h
    subst values
    exact encodeMany_get_inv codeEncoding _ encodedValues index encoded hv selected

/-- An encoded portable event identifies both the typed event and next state. -/
public theorem encodeOne_portable_inv (branch : Event × LocalState) (event : PortableEvent)
    (nextEncoded : SValue)
    (h : encodeOne codeEncoding branch = some (.list [.symbol "transition", portableEventEncoding event, nextEncoded])) :
    ∃ next, branch = (portableEventMeaning event, next) ∧ stateEncoding next = nextEncoded := by
  rcases branch with ⟨actual, next⟩
  cases actual <;> cases next <;> cases event <;>
    simp_all [encodeOne, branchEncoding, portableEventMeaning, portableEventEncoding,
      stateEncoding, liveEncoding, valueEncoding]
  all_goals cases ‹Value› <;> simp_all
  all_goals cases ‹Value› <;> simp_all

/-- A source-selected portable transition determines the typed transition and
its complete successor state. -/
public theorem dispatch_portable_reflects (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (values : List SValue)
    (event : PortableEvent) (nextEncoded : SValue)
    (dispatch : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list values))
    (selected : values[index]? = some (.list [.symbol "transition", portableEventEncoding event, nextEncoded])) :
    ∃ next, (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
      some (portableEventMeaning event, next) ∧ stateEncoding next = nextEncoded := by
  obtain ⟨branch, chosen, encoded⟩ := dispatch_choice_reflects env code valid queue mailbox index values _ dispatch selected
  obtain ⟨next, rfl, nextEq⟩ := encodeOne_portable_inv branch event nextEncoded encoded
  exact ⟨next, chosen, nextEq⟩

end Lynx.Shen.GeneratedShenSyntax
