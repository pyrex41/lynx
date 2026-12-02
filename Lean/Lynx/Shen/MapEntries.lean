module

public import Lynx.Term
public import Lynx.Shen.MapPermutation
public import Lynx.Modules.Erlang.maps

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

private theorem lookup_hit {entries : List (Term × Term)} {key : Term}
    (present : (Term.mapLookup entries key).isSome = true) :
    ∃ entry ∈ entries, Term.compareExact (Term.fuel key entry.1) key entry.1 = .eq ∧
      Term.mapLookup entries key = some entry.2 := by
  unfold Term.mapLookup at present ⊢
  simp only [Option.isSome_map] at present
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp present
  have hit := List.find?_some found
  rw [Term.equalExact_eq_decide] at hit
  exact ⟨entry, List.mem_of_find?_eq_some found, of_decide_eq_true hit, by rw [found]; rfl⟩

/-- Permuting bindings with distinct exact keys preserves the value found by
every query, including queries with a different representation of a key. -/
public theorem lookup_permutation {left right : List (Term × Term)}
    (distinct : left.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq))
    (ordering : left.Perm right) (key : Term) :
    Term.mapLookup left key = Term.mapLookup right key := by
  have transfer (entry : Term × Term) (same : Term.compareExact (Term.fuel key entry.1) key entry.1 = .eq)
      {entries : List (Term × Term)} (member : entry ∈ entries) :
      (Term.mapLookup entries key).isSome = true := by
    rw [Term.mapLookup_congr same entries]
    exact lookup_present member
  cases l : (Term.mapLookup left key).isSome <;> cases r : (Term.mapLookup right key).isSome
  · cases leftValue : Term.mapLookup left key <;>
      cases rightValue : Term.mapLookup right key <;> simp_all
  · obtain ⟨entry, member, same, _⟩ := lookup_hit r
    rw [transfer entry same (ordering.mem_iff.mpr member)] at l
    contradiction
  · obtain ⟨entry, member, same, _⟩ := lookup_hit l
    rw [transfer entry same (ordering.mem_iff.mp member)] at r
    contradiction
  · obtain ⟨a, ma, qa, ha⟩ := lookup_hit l
    obtain ⟨b, mb, qb, hb⟩ := lookup_hit r
    have same := Term.compareExact_eq_trans (Term.compareExact_eq_symm qa) qb
    rw [ha, hb, exact_unique distinct ma (ordering.mem_iff.mpr mb) same]

/-- A permutation of bindings with distinct exact keys denotes the same map. -/
public theorem exact_permutation {left right : List (Term × Term)}
    (distinct : left.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq))
    (ordering : left.Perm right) :
    Term.compareExact (Term.fuel (.map left) (.map right)) (.map left) (.map right) = .eq := by
  apply Term.map_compareExact_eq_of_lookup
  intro key
  rw [lookup_permutation distinct ordering key]
  cases Term.mapLookup right key with
  | none => exact .none
  | some value => exact .some (by simp)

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
  obtain ⟨entry', member', same, _⟩ := lookup_hit present
  have equal := exact_unique distinct member (Term.mem_of_mem_mapEntries member') same
  simpa [equal] using member'

private theorem lookup_distinct_binding {entries : List (Term × Term)} {entry : Term × Term}
    (distinct : entries.Pairwise apart) (member : entry ∈ entries) :
    Term.mapLookup entries entry.1 = some entry.2 := by
  obtain ⟨found, member', same, result⟩ := lookup_hit (lookup_present member)
  have equal := exact_unique distinct member member' same
  simpa only [← equal] using result

/-- A visible list may drop shadowed entries. If it preserves lookups and
each exact key has a single representation in the source, opaque enumeration
produces a permutation of that visible list. -/
public theorem visible_permutation {entries visible : List (Term × Term)}
    (distinct : visible.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq))
    (subset : visible ⊆ entries)
    (preserved : ∀ key, Term.mapLookup visible key = Term.mapLookup entries key)
    (sameKey : ∀ a ∈ entries, ∀ b ∈ entries,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1) :
    visible.Perm (Term.mapEntries entries) := by
  apply (List.perm_ext_iff_of_nodup (nodup_of_distinct distinct)
    (nodup_of_distinct (Term.mapEntries_distinct entries))).mpr
  intro entry
  constructor
  · intro member
    have present := lookup_present member
    rw [preserved, ← Term.mapLookup_mapEntries] at present
    obtain ⟨found, member', exactKey, _⟩ := lookup_hit present
    have keys := sameKey entry (subset member) found (Term.mem_of_mem_mapEntries member') exactKey
    have values : entry.2 = found.2 := Option.some.inj <|
      (lookup_distinct_binding distinct member).symm.trans <|
        (preserved entry.1).trans (keys ▸ Term.mapLookup_of_mem_mapEntries member')
    have equal := Prod.ext keys values
    simpa only [equal] using member'
  · intro member
    have present := lookup_present member
    rw [Term.mapLookup_mapEntries, ← preserved] at present
    obtain ⟨found, member', exactKey, _⟩ := lookup_hit present
    have keys := sameKey entry (Term.mem_of_mem_mapEntries member) found (subset member') exactKey
    have values : entry.2 = found.2 := Option.some.inj <|
      (Term.mapLookup_of_mem_mapEntries member).symm.trans <|
        (preserved entry.1).symm.trans (keys ▸ lookup_distinct_binding distinct member')
    have equal := Prod.ext keys values
    simpa only [equal] using member'

/-- A successful exhaustive check covers the order used by the opaque Lean
model for a map whose bindings already have distinct exact keys. -/
public theorem check_enumeration {entries : List (Term × Term)}
    (distinct : entries.Pairwise
      (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq))
    {property : List (Term × Term) → Bool}
    (checked : (MapPermutation.permutations entries).all property = true) :
    property (Term.mapEntries entries) = true :=
  MapPermutation.all_sound checked (permutation distinct)

private def different (key : Term) (binding : Term × Term) : Bool :=
  !(Term.equalExact (Term.fuel key binding.1) key binding.1)

/-- Retain the first occurrence of each exact key. -/
@[expose] public def firstBindings : List (Term × Term) → List (Term × Term)
  | [] => []
  | head :: tail => head :: (firstBindings tail).filter
      (fun binding => !(Term.equalExact (Term.fuel head.1 binding.1) head.1 binding.1))

private theorem lookup_filter_other (key query : Term) (bindings : List (Term × Term))
    (apart : Term.compareExact (Term.fuel query key) query key ≠ .eq) :
    Term.mapLookup (bindings.filter (different key)) query = Term.mapLookup bindings query := by
  induction bindings with
  | nil => rfl
  | cons head tail ih =>
    by_cases removed : Term.compareExact (Term.fuel key head.1) key head.1 = .eq
    · have miss : Term.compareExact (Term.fuel query head.1) query head.1 ≠ .eq :=
        fun hit => apart (Term.compareExact_eq_trans hit (Term.compareExact_eq_symm removed))
      simpa [different, removed, Term.mapLookup, miss] using ih
    · simp only [different, Term.equalExact_eq_decide, removed, decide_false, Bool.not_false,
        List.filter_cons, ite_true, Term.mapLookup, List.find?_cons] at *
      split <;> simp_all

private theorem firstBindings_subset (entries : List (Term × Term)) :
    firstBindings entries ⊆ entries := by
  induction entries with
  | nil => simp [firstBindings]
  | cons head tail ih =>
    intro binding member
    rcases List.mem_cons.mp member with equal | member
    · exact List.mem_cons.mpr (Or.inl equal)
    · exact List.mem_cons.mpr (Or.inr (ih (List.mem_filter.mp member).1))

private theorem firstBindings_distinct (entries : List (Term × Term)) :
    (firstBindings entries).Pairwise apart := by
  induction entries with
  | nil => simp [firstBindings]
  | cons head tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih.filter _⟩
    intro binding member
    have keep := (List.mem_filter.mp member).2
    simpa [different, apart, Term.equalExact_eq_decide] using keep

/-- Dropping shadowed entries preserves every lookup, including missing keys. -/
public theorem firstBindings_lookup (entries : List (Term × Term)) (query : Term) :
    Term.mapLookup (firstBindings entries) query = Term.mapLookup entries query := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    by_cases hit : Term.compareExact (Term.fuel query head.1) query head.1 = .eq
    · simp [firstBindings, Term.mapLookup, Term.equalExact_eq_decide, hit]
    · have rest := lookup_filter_other head.1 query (firstBindings tail) hit
      simpa [firstBindings, different, Term.mapLookup, Term.equalExact_eq_decide, hit] using rest.trans ih

/-- The first-binding reference view enumerates the same raw entries as Lean
when equal keys in the input have a single representation. -/
public theorem firstBindings_permutation {entries : List (Term × Term)}
    (sameKey : ∀ a ∈ entries, ∀ b ∈ entries,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1) :
    (firstBindings entries).Perm (Term.mapEntries entries) :=
  visible_permutation (firstBindings_distinct entries) (firstBindings_subset entries)
    (firstBindings_lookup entries) sameKey

/-- A map fold with commuting callback applications can be evaluated in the
reference first-binding order, including when the input shadows a key. -/
public theorem fold_firstBindings [Monad m] [LawfulMonad m] [MonadExceptOf Exception m]
    [Dispatch m] (dispatcher : Dispatcher) (external : Bool) (moduleName functionName : String)
    (captures : Array Term) (initial : Term) {entries : List (Term × Term)}
    (sameKey : ∀ a ∈ entries, ∀ b ∈ entries,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1)
    (commute : let step := fun (state : Term) (entry : Term × Term) =>
        (Dispatch.dispatch dispatcher (.function external moduleName functionName 3 captures)
          #[entry.1, entry.2, state] : m Term)
      ∀ a ∈ firstBindings entries, ∀ b ∈ firstBindings entries, ∀ state,
        (step state a >>= fun next => step next b) = (step state b >>= fun next => step next a)) :
    Erlang.maps.«fold/3» (m := m) dispatcher (.function external moduleName functionName 3 captures)
        initial (.map entries) =
      (firstBindings entries).foldlM (fun state entry =>
        Dispatch.dispatch dispatcher (.function external moduleName functionName 3 captures)
          #[entry.1, entry.2, state]) initial := by
  rw [Erlang.maps.«fold/3»]
  symm
  exact MapPermutation.foldlM_permutation _ (firstBindings_permutation sameKey) commute initial

private theorem mapM_of_pure [Monad m] [LawfulMonad m] (step : α → m β) (select : α → β)
    (entries : List α) (returns : ∀ entry ∈ entries, step entry = pure (select entry)) :
    entries.mapM step = pure (entries.map select) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    have next := returns entry (by simp)
    have tail := ih (fun other member => returns other (List.mem_cons_of_mem _ member))
    simp [List.mapM_cons, next, tail]

/-- When every visible callback returns a Boolean without effects, filtering
the filtered Lean map compares exactly equal to the map selected by the
reference first-binding view. -/
public theorem filter_firstBindings [Monad m] [LawfulMonad m] [MonadExceptOf Exception m]
    [Dispatch m] (dispatcher : Dispatcher) (external : Bool) (moduleName functionName : String)
    (captures : Array Term) {entries : List (Term × Term)} (keep : Term × Term → Bool)
    (sameKey : ∀ a ∈ entries, ∀ b ∈ entries,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1)
    (callback : ∀ entry ∈ firstBindings entries,
      (Dispatch.dispatch dispatcher (.function external moduleName functionName 2 captures)
        #[entry.1, entry.2] : m Term) = pure (if keep entry then Term.true else Term.false)) :
    ∃ kept,
      let expected := Term.map ((firstBindings entries).filter keep)
      Term.equalExact (Term.fuel expected (.map kept)) expected (.map kept) = true ∧
      Erlang.maps.«filter/2» (m := m) dispatcher
        (.function external moduleName functionName 2 captures) (.map entries) = pure (.map kept) := by
  let predicate := Term.function external moduleName functionName 2 captures
  let step (entry : Term × Term) : m (Option (Term × Term)) := do
    match ← Dispatch.dispatch dispatcher predicate #[entry.1, entry.2] with
    | .atom "true" => pure (some entry)
    | .atom "false" => pure none
    | other => throw (.error (.tuple #[.atom "case_clause", other]))
  have ordering := firstBindings_permutation sameKey
  refine ⟨(Term.mapEntries entries).filter keep, ?_, ?_⟩
  · rw [Term.equalExact_eq_decide]
    exact decide_eq_true (exact_permutation ((firstBindings_distinct entries).filter keep)
      (ordering.filter keep))
  let select (entry : Term × Term) := if keep entry then some entry else none
  have run : (Term.mapEntries entries).mapM step = pure ((Term.mapEntries entries).map select) := by
    apply mapM_of_pure
    intro entry member
    have selected := callback entry (ordering.mem_iff.mpr member)
    cases retain : keep entry <;> simp [step, predicate, select, selected, retain, Term.true, Term.false]
  have selected : ∀ (pairs : List (Term × Term)), (pairs.map select).reduceOption = pairs.filter keep := by
    intro pairs
    induction pairs with
    | nil => rfl
    | cons entry rest ih =>
      simp [select, List.reduceOption] at ih
      cases retain : keep entry <;> simp [select, retain, List.reduceOption, ih]
  change (do
    let kept ← (Term.mapEntries entries).mapM step
    pure (Term.map kept.reduceOption)) = _
  rw [run]
  simp [selected]

/-- An effect-free intersection callback gives the same exact map on every
permitted enumeration of the left map. The right map is queried by key. -/
public theorem intersect_firstBindings [Monad m] [LawfulMonad m] [MonadExceptOf Exception m]
    [Dispatch m] (dispatcher : Dispatcher) (external : Bool) (moduleName functionName : String)
    (captures : Array Term) {left : List (Term × Term)} (right : List (Term × Term))
    (combine : Term → Term → Term → Term)
    (sameKey : ∀ a ∈ left, ∀ b ∈ left,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1)
    (callback : ∀ entry ∈ firstBindings left, ∀ value, Term.mapLookup right entry.1 = some value →
      (Dispatch.dispatch dispatcher (.function external moduleName functionName 3 captures)
        #[entry.1, entry.2, value] : m Term) = pure (combine entry.1 entry.2 value)) :
    ∃ kept,
      let expected := Term.map ((firstBindings left).filterMap fun entry =>
        (Term.mapLookup right entry.1).map fun value => (entry.1, combine entry.1 entry.2 value))
      Term.equalExact (Term.fuel expected (.map kept)) expected (.map kept) = true ∧
      Erlang.maps.«intersect_with/3» (m := m) dispatcher
        (.function external moduleName functionName 3 captures) (.map left) (.map right) = pure (.map kept) := by
  let combiner := Term.function external moduleName functionName 3 captures
  let select (entry : Term × Term) :=
    (Term.mapLookup right entry.1).map fun value => (entry.1, combine entry.1 entry.2 value)
  let step (entry : Term × Term) : m (Option (Term × Term)) :=
    match Term.mapLookup right entry.1 with
    | some value =>
      (fun result => some (entry.1, result)) <$>
        Dispatch.dispatch dispatcher combiner #[entry.1, entry.2, value]
    | none => pure none
  have ordering := firstBindings_permutation sameKey
  refine ⟨(Term.mapEntries left).filterMap select, ?_, ?_⟩
  · have distinct : ((firstBindings left).filterMap select).Pairwise apart := by
      apply List.pairwise_filterMap.mpr
      apply (firstBindings_distinct left).imp
      intro a b different out leftHit out' rightHit
      cases hA : Term.mapLookup right a.1 <;> cases hB : Term.mapLookup right b.1 <;>
        simp [select, hA, hB] at leftHit rightHit
      subst out
      subst out'
      exact different
    rw [Term.equalExact_eq_decide]
    exact decide_eq_true (exact_permutation distinct (ordering.filterMap select))
  have run : (Term.mapEntries left).mapM step = pure ((Term.mapEntries left).map select) := by
    apply mapM_of_pure
    intro entry member
    cases lookup : Term.mapLookup right entry.1 with
    | none => simp [step, select, lookup]
    | some value =>
      have result := callback entry (ordering.mem_iff.mpr member) value lookup
      simp [step, combiner, select, lookup, result]
  change (do
    let kept ← (Term.mapEntries left).mapM step
    pure (Term.map kept.reduceOption)) = _
  rw [run]
  simp [List.reduceOption, List.filterMap_map, Function.comp_def]

private theorem lookup_append (left right : List (Term × Term)) (key : Term) :
    Term.mapLookup (left ++ right) key = (Term.mapLookup left key).or (Term.mapLookup right key) := by
  simp only [Term.mapLookup, List.find?_append]
  cases left.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1) <;> rfl

/-- An effect-free merge callback gives the same exact map on every permitted
enumeration of the right map. Original left entries are retained behind the
combined bindings so collisions use the callback result. -/
public theorem merge_firstBindings [Monad m] [LawfulMonad m] [MonadExceptOf Exception m]
    [Dispatch m] (dispatcher : Dispatcher) (external : Bool) (moduleName functionName : String)
    (captures : Array Term) (left : List (Term × Term)) {right : List (Term × Term)}
    (combine : Term → Term → Term → Term)
    (sameKey : ∀ a ∈ right, ∀ b ∈ right,
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a.1 = b.1)
    (callback : ∀ entry ∈ firstBindings right, ∀ value, Term.mapLookup left entry.1 = some value →
      (Dispatch.dispatch dispatcher (.function external moduleName functionName 3 captures)
        #[entry.1, value, entry.2] : m Term) = pure (combine entry.1 value entry.2)) :
    ∃ kept,
      let expected := Term.map (((firstBindings right).map fun entry =>
        match Term.mapLookup left entry.1 with
        | some value => (entry.1, combine entry.1 value entry.2)
        | none => entry) ++ left)
      Term.equalExact (Term.fuel expected (.map kept)) expected (.map kept) = true ∧
      Erlang.maps.«merge_with/3» (m := m) dispatcher
        (.function external moduleName functionName 3 captures) (.map left) (.map right) = pure (.map kept) := by
  let combiner := Term.function external moduleName functionName 3 captures
  let select (entry : Term × Term) :=
    match Term.mapLookup left entry.1 with
    | some value => (entry.1, combine entry.1 value entry.2)
    | none => entry
  let step (entry : Term × Term) : m (Term × Term) :=
    match Term.mapLookup left entry.1 with
    | some value =>
      (fun result => (entry.1, result)) <$> Dispatch.dispatch dispatcher combiner #[entry.1, value, entry.2]
    | none => pure entry
  have ordering := firstBindings_permutation sameKey
  refine ⟨(Term.mapEntries right).map select ++ left, ?_, ?_⟩
  · have keyPreserved (entry : Term × Term) : (select entry).1 = entry.1 := by
      simp only [select]
      split <;> rfl
    have distinct : ((firstBindings right).map select).Pairwise apart := by
      rw [List.pairwise_map]
      apply (firstBindings_distinct right).imp
      intro a b different
      simpa only [apart, keyPreserved] using different
    rw [Term.equalExact_eq_decide]
    apply decide_eq_true
    apply Term.map_compareExact_eq_of_lookup
    intro key
    rw [lookup_append, lookup_append, lookup_permutation distinct (ordering.map select) key]
    cases (Term.mapLookup ((Term.mapEntries right).map select) key).or
        (Term.mapLookup left key) with
    | none => exact .none
    | some value => exact .some (by simp)
  have run : (Term.mapEntries right).mapM step = pure ((Term.mapEntries right).map select) := by
    apply mapM_of_pure
    intro entry member
    cases lookup : Term.mapLookup left entry.1 with
    | none => simp [step, select, lookup]
    | some value =>
      have result := callback entry (ordering.mem_iff.mpr member) value lookup
      simp [step, combiner, select, lookup, result]
  change (do
    let kept ← (Term.mapEntries right).mapM step
    pure (Term.map (kept ++ left))) = _
  rw [run]
  simp

private def exactKey : Setoid Term where
  r key other := Term.compareExact (Term.fuel key other) key other = .eq
  iseqv := ⟨fun _ => by simp, Term.compareExact_eq_symm, Term.compareExact_eq_trans⟩

private def indexedValue (binding : Term × Term) : Quotient exactKey × Term :=
  (Quotient.mk exactKey binding.1, binding.2)

private theorem indexedNodup {bindings : List (Term × Term)}
    (distinct : bindings.Pairwise apart) : (bindings.map indexedValue).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply distinct.imp
  intro a b apart equal
  have keyEqual := congrArg Prod.fst equal
  exact apart (Quotient.exact keyEqual)

private theorem indexedValue_eq {a b : Term × Term}
    (same : Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq)
    (value : a.2 = b.2) : indexedValue a = indexedValue b :=
  Prod.ext (Quotient.sound same) value

/-- The values of the first-binding view enumerate exactly the values of Lean's
opaque enumeration, even when distinct representations share an exact key. -/
public theorem firstBindings_values_permutation (entries : List (Term × Term)) :
    ((firstBindings entries).map Prod.snd).Perm ((Term.mapEntries entries).map Prod.snd) := by
  have matched : ((firstBindings entries).map indexedValue).Perm
      ((Term.mapEntries entries).map indexedValue) := by
    apply (List.perm_ext_iff_of_nodup (indexedNodup (firstBindings_distinct entries))
      (indexedNodup (Term.mapEntries_distinct entries))).mpr
    intro item
    simp only [List.mem_map]
    constructor
    · rintro ⟨binding, member, rfl⟩
      have present := lookup_present member
      rw [firstBindings_lookup, ← Term.mapLookup_mapEntries] at present
      obtain ⟨other, inOther, same, _⟩ := lookup_hit present
      have values : binding.2 = other.2 := Option.some.inj <|
        (lookup_distinct_binding (firstBindings_distinct entries) member).symm.trans <|
          (firstBindings_lookup entries binding.1).trans <|
            (Term.mapLookup_congr same entries).trans (Term.mapLookup_of_mem_mapEntries inOther)
      exact ⟨other, inOther, (indexedValue_eq same values).symm⟩
    · rintro ⟨binding, member, rfl⟩
      have present := lookup_present member
      rw [Term.mapLookup_mapEntries, ← firstBindings_lookup] at present
      obtain ⟨other, inOther, same, lookup⟩ := lookup_hit present
      have values : binding.2 = other.2 := Option.some.inj <|
        (Term.mapLookup_of_mem_mapEntries member).symm.trans <|
          (firstBindings_lookup entries binding.1).symm.trans lookup
      exact ⟨other, inOther, (indexedValue_eq same values).symm⟩
  simpa [List.map_map, Function.comp_def, indexedValue] using matched.map Prod.snd

/-- Exhaustive checks of the visible values cover the model's value traversal. -/
public theorem check_values {entries : List (Term × Term)}
    {property : List Term → Bool}
    (checked : (MapPermutation.permutations ((firstBindings entries).map Prod.snd)).all
      property = true) : property ((Term.mapEntries entries).map Prod.snd) = true :=
  MapPermutation.all_sound checked (firstBindings_values_permutation entries)

end Lynx.Shen.MapEntries
