module

public import Lynx.Shen.ScopedReturnFacts

/-! The ordered dictionary fragment of `ss.lookup` and `ss.remove`.
The comparison oracle is deliberately a parameter: relating `sr.equal` to
runtime exact equality requires a separate proof, not an assumption that
unknown symbolic keys are distinct. -/

namespace Lynx.Shen.SymbolicDictionaryKeys

public inductive Comparison where
  | yes | no | unknown
  deriving DecidableEq

public abbrev Dictionary (α : Type) := List (α × α)

@[expose] public def lookup {α : Type} (compare : α → α → Comparison)
    (undefined : α) (key : α) : Dictionary α → Option α
  | [] => some undefined
  | (stored, value) :: rest =>
      match compare key stored with
      | .yes => some value
      | .no => lookup compare undefined key rest
      | .unknown => none

@[expose] public def remove {α : Type} (compare : α → α → Comparison)
    (key : α) : Dictionary α → Option (Dictionary α)
  | [] => some []
  | (stored, value) :: rest =>
      match compare key stored with
      | .yes => remove compare key rest
      | .no => (remove compare key rest).map ((stored, value) :: ·)
      | .unknown => none

/-- A known comparison remains known after substitution. Unknown comparisons
carry no obligation: the symbolic helper blocks rather than guessing. -/
@[expose] public def Stable {α β : Type} (resolve : α → β)
    (symbolic : α → α → Comparison) (concrete : β → β → Comparison) : Prop :=
  ∀ a b, symbolic a b ≠ .unknown → concrete (resolve a) (resolve b) = symbolic a b

@[expose] public def resolveDictionary {α β : Type} (resolve : α → β)
    (entries : Dictionary α) : Dictionary β :=
  entries.map fun (key, value) => (resolve key, resolve value)

/-- Every successful symbolic lookup returns the resolved concrete result. -/
public theorem lookup_stable {α β : Type} (resolve : α → β)
    (symbolic : α → α → Comparison) (concrete : β → β → Comparison)
    (stable : Stable resolve symbolic concrete) (undefined key : α)
    (entries : Dictionary α) (result : α)
    (success : lookup symbolic undefined key entries = some result) :
    lookup concrete (resolve undefined) (resolve key) (resolveDictionary resolve entries) =
      some (resolve result) := by
  induction entries with
  | nil =>
      simp [lookup] at success
      subst result
      rfl
  | cons pair rest ih =>
      obtain ⟨stored, value⟩ := pair
      cases cmp : symbolic key stored with
      | yes =>
          have eq := stable key stored (by rw [cmp]; decide)
          simp [cmp] at eq
          simp [lookup, cmp] at success
          subst result
          simp [resolveDictionary, lookup, eq]
      | no =>
          have eq := stable key stored (by rw [cmp]; decide)
          simp [cmp] at eq
          simp [lookup, cmp] at success
          simpa [resolveDictionary, lookup, eq] using ih success
      | unknown => simp [lookup, cmp] at success

/-- Removal commutes with substitution, including the order of retained entries,
whenever every comparison needed by the symbolic helper succeeds. -/
public theorem remove_stable {α β : Type} (resolve : α → β)
    (symbolic : α → α → Comparison) (concrete : β → β → Comparison)
    (stable : Stable resolve symbolic concrete) (key : α)
    (entries result : Dictionary α)
    (success : remove symbolic key entries = some result) :
    remove concrete (resolve key) (resolveDictionary resolve entries) =
      some (resolveDictionary resolve result) := by
  induction entries generalizing result with
  | nil =>
      simp [remove] at success
      subst result
      rfl
  | cons pair rest ih =>
      obtain ⟨stored, value⟩ := pair
      cases cmp : symbolic key stored with
      | yes =>
          have eq := stable key stored (by rw [cmp]; decide)
          simp [cmp] at eq
          simp [remove, cmp] at success
          simpa [resolveDictionary, remove, eq] using ih result success
      | no =>
          have eq := stable key stored (by rw [cmp]; decide)
          simp [cmp] at eq
          simp only [remove, cmp] at success
          cases h : remove symbolic key rest with
          | none => simp [h] at success
          | some retained =>
              simp [h] at success
              subst result
              have step := ih retained h
              simpa [resolveDictionary, remove, eq] using congrArg
                (Option.map ((resolve stored, resolve value) :: ·)) step
      | unknown => simp [remove, cmp] at success

end Lynx.Shen.SymbolicDictionaryKeys
