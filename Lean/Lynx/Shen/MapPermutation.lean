module

public import Init.Data.List.Perm

/-! A reference for the insertion-based enumeration used to check unordered
map traversals. The result is complete even when the input contains duplicates. -/

namespace Lynx.Shen.MapPermutation

@[expose] public def insertEverywhere (value : α) : List α → List (List α)
  | [] => [[value]]
  | head :: tail =>
    (value :: head :: tail) :: (insertEverywhere value tail).map (head :: ·)

@[expose] public def permutations : List α → List (List α)
  | [] => [[]]
  | head :: tail => (permutations tail).flatMap (insertEverywhere head)

private theorem insert_sound {value : α} {tail result : List α}
    (member : result ∈ insertEverywhere value tail) : (value :: tail).Perm result := by
  induction tail generalizing result with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at member
    subst result
    exact .refl _
  | cons head tail ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at member
    rcases member with equal | ⟨rest, member, rfl⟩
    · subst result
      exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((ih member).cons head)

private theorem insert_split (value : α) (before after : List α) :
    before ++ value :: after ∈ insertEverywhere value (before ++ after) := by
  induction before with
  | nil => cases after <;> simp [insertEverywhere]
  | cons head tail ih =>
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

/-- The search visits exactly the permutations of its input. -/
public theorem mem_permutations_iff {input result : List α} :
    result ∈ permutations input ↔ input.Perm result := by
  induction input generalizing result with
  | nil => simp [permutations]
  | cons head tail ih =>
    simp only [permutations, List.mem_flatMap]
    constructor
    · rintro ⟨rest, inRest, inResult⟩
      exact ((ih.mp inRest).cons head).trans (insert_sound inResult)
    · intro perm
      obtain ⟨before, after, rfl⟩ := List.append_of_mem (perm.subset List.mem_cons_self)
      have rest : tail.Perm (before ++ after) :=
        (perm.trans List.perm_middle).cons_inv
      exact ⟨before ++ after, ih.mpr rest, insert_split head before after⟩

/-- A successful finite check establishes the property for every ordering. -/
public theorem all_sound {input : List α} {property : List α → Bool}
    (checked : (permutations input).all property = true)
    {result : List α} (ordering : input.Perm result) : property result = true :=
  List.all_eq_true.mp checked result (mem_permutations_iff.mpr ordering)

end Lynx.Shen.MapPermutation
