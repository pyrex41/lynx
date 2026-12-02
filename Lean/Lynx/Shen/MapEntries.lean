module

public import Lynx.Term
public import Lynx.Shen.MapPermutation

/-! Connect the opaque Erlang map enumeration to exhaustive permutation
checking when the source entries already have distinct exact keys. -/

namespace Lynx.Shen.MapEntries

open Lynx

private abbrev apart (a b : Term × Term) : Prop :=
  Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq

private theorem exact_unique {entries : List (Term × Term)} (distinct : entries.Pairwise apart)
    {a b : Term × Term} (ma : a ∈ entries) (mb : b ∈ entries)
    (same : Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq) : a = b := by
  induction entries with
  | nil => simp at ma
  | cons head tail ih =>
    obtain ⟨apartHead, distinctTail⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp ma with eqA | maTail
    · subst a
      rcases List.mem_cons.mp mb with eqB | mbTail
      · exact eqB.symm
      · exact False.elim (apartHead b mbTail same)
    · rcases List.mem_cons.mp mb with eqB | mbTail
      · subst b
        exact False.elim (apartHead a maTail (Term.compareExact_eq_symm same))
      · exact ih distinctTail maTail mbTail

private theorem lookup_present {entries : List (Term × Term)} {entry : Term × Term}
    (member : entry ∈ entries) : (Term.mapLookup entries entry.1).isSome = true := by
  rw [Term.mapLookup]
  simp only [Term.equalExact_eq_decide, Option.isSome_map]
  cases found : entries.find? (fun pair =>
      decide (Term.compareExact (Term.fuel entry.1 pair.1) entry.1 pair.1 = .eq)) with
  | some _ => rfl
  | none =>
    have absent := List.find?_eq_none.mp found entry member
    simp at absent

private theorem nodup_of_distinct {entries : List (Term × Term)}
    (distinct : entries.Pairwise apart) : entries.Nodup :=
  distinct.imp fun h equal => by subst equal; exact h (by simp)

/-- If original keys are all distinct, every opaque enumeration is a
permutation of the original list of bindings. -/
public theorem permutation {entries : List (Term × Term)}
    (distinct : entries.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq)) :
    entries.Perm (Term.mapEntries entries) := by
  apply (List.perm_ext_iff_of_nodup (nodup_of_distinct distinct)
    (nodup_of_distinct (Term.mapEntries_distinct entries))).mpr
  intro entry
  refine ⟨?_, Term.mem_of_mem_mapEntries⟩
  intro member
  have present := lookup_present member
  rw [← Term.mapLookup_mapEntries] at present
  change ((List.find? _ _).map Prod.snd).isSome = true at present
  simp only [Option.isSome_map] at present
  obtain ⟨entry', found⟩ := Option.isSome_iff_exists.mp present
  have member' := List.mem_of_find?_eq_some found
  have same : Term.compareExact (Term.fuel entry.1 entry'.1) entry.1 entry'.1 = .eq := by
    have hit := List.find?_some found
    rw [Term.equalExact_eq_decide] at hit
    exact of_decide_eq_true hit
  have equal := exact_unique distinct member (Term.mem_of_mem_mapEntries member') same
  simpa [equal] using member'

/-- A successful exhaustive check covers the order used by the opaque Lean
model for a map whose bindings already have distinct exact keys. -/
public theorem check_enumeration {entries : List (Term × Term)}
    (distinct : entries.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq))
    {property : List (Term × Term) → Bool}
    (checked : (MapPermutation.permutations entries).all property = true) :
    property (Term.mapEntries entries) = true :=
  MapPermutation.all_sound checked (permutation distinct)

end Lynx.Shen.MapEntries
