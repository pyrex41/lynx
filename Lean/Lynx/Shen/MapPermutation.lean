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

/-- An evaluation either finishes or reaches an enumeration whose order is
still unassigned. A finished value is true only for a successful true return. -/
public inductive Decision (Key Entry : Type)
  | finished (success : Bool)
  | choose (key : Key) (visible : List Entry)

/-- Rerun an evaluator with each possible ordering of the next map it reaches.
The depth and map size bounds reject any branch they would have to skip. -/
@[expose] public def check (evaluate : List (Key × List Entry) → Decision Key Entry)
    (maxEntries : Nat) : Nat → List (Key × List Entry) → Bool
  | 0, _ => false
  | depth + 1, assignments =>
    match evaluate assignments with
    | .finished success => success
    | .choose key visible =>
      visible.length ≤ maxEntries &&
        (permutations visible).all fun order =>
          check evaluate maxEntries depth ((key, order) :: assignments)

/-- A complete sequence of choices may use any permutation at each request.
The next request can depend on all choices made so far. -/
public inductive Resolution
    (evaluate : List (Key × List Entry) → Decision Key Entry) :
    List (Key × List Entry) → Bool → Prop
  | finished {assignments success}
      (returned : evaluate assignments = .finished success) :
      Resolution evaluate assignments success
  | choose {assignments key visible order success}
      (request : evaluate assignments = .choose key visible)
      (ordering : visible.Perm order)
      (rest : Resolution evaluate ((key, order) :: assignments) success) :
      Resolution evaluate assignments success

/-- If checking succeeds, every finite resolution returns true. -/
public theorem check_sound {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments success}
    (checked : check evaluate maxEntries depth assignments = true)
    (resolution : Resolution evaluate assignments success) : success = true := by
  induction resolution generalizing depth with
  | finished returned =>
    cases depth with
    | zero => simp [check] at checked
    | succ depth => simpa [check, returned] using checked
  | choose request ordering rest ih =>
    cases depth with
    | zero => simp [check] at checked
    | succ depth =>
      simp only [check, request, Bool.and_eq_true] at checked
      exact ih (all_sound checked.2 ordering)

end Lynx.Shen.MapPermutation
