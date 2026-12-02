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

private theorem fold_bind [Monad m] [LawfulMonad m]
    (step : Result → Entry → m Result) (entries : List Entry) (initial : m Result) :
    entries.foldl (fun state entry => state >>= fun value => step value entry) initial =
      initial >>= fun value => entries.foldlM step value := by
  induction entries generalizing initial with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, ih, List.foldlM_cons, bind_assoc]

/-- A fold is independent of traversal order if adjacent entries commute in
the monad, including their errors or other effects. -/
public theorem foldlM_permutation [Monad m] [LawfulMonad m]
    (step : Result → Entry → m Result) {left right : List Entry}
    (ordering : left.Perm right)
    (commute : ∀ a ∈ left, ∀ b ∈ left, ∀ state,
      (step state a >>= fun next => step next b) = (step state b >>= fun next => step next a))
    (initial : Result) : left.foldlM step initial = right.foldlM step initial := by
  let run (state : m Result) (entry : Entry) := state >>= fun value => step value entry
  have commuteRun : ∀ a ∈ left, ∀ b ∈ left, ∀ state, run (run state a) b = run (run state b) a := by
    intro a ma b mb state
    simp only [run, bind_assoc]
    congr 1
    funext value
    exact commute a ma b mb value
  have equal := ordering.foldl_eq' commuteRun (pure initial)
  simpa only [run, fold_bind, pure_bind] using equal

/-- An evaluation may finish, block, or reach an enumeration whose order is
still unassigned. A finished value is true only for a successful true return;
false records a definitive non-true outcome. -/
public inductive Decision (Key Entry : Type)
  | finished (success : Bool)
  | blocked
  | choose (key : Key) (visible : List Entry)

/-- Rerun an evaluator with each possible ordering of the next map it reaches.
The depth and map size bounds reject any branch they would have to skip. -/
@[expose] public def check (evaluate : List (Key × List Entry) → Decision Key Entry)
    (maxEntries : Nat) : Nat → List (Key × List Entry) → Bool
  | 0, _ => false
  | depth + 1, assignments =>
    match evaluate assignments with
    | .finished success => success
    | .blocked => false
    | .choose key visible =>
      visible.length ≤ maxEntries &&
        (permutations visible).all fun order =>
          check evaluate maxEntries depth ((key, order) :: assignments)

private theorem sumRuns_member {cost : α → Option Nat} {choices : List α}
    {total : Nat} (counted : (choices.mapM cost).map List.sum = some total)
    {choice : α} (member : choice ∈ choices) :
    ∃ runs ≤ total, cost choice = some runs := by
  induction choices generalizing total with
  | nil => simp at member
  | cons head tail ih =>
    cases hh : cost head with
    | none => simp [List.mapM_cons, hh] at counted
    | some headRuns =>
      cases ht : tail.mapM cost with
      | none => simp [List.mapM_cons, hh, ht] at counted
      | some tailRuns =>
        simp [List.mapM_cons, hh, ht] at counted
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨headRuns, counted ▸ Nat.le_add_right .., hh⟩
        · obtain ⟨runs, bound, ran⟩ := ih (total := tailRuns.sum) (by simp [ht]) inTail
          exact ⟨runs, Nat.le_trans bound (counted ▸ Nat.le_add_left ..), ran⟩

/-- Count one evaluation at each reachable search node, rejecting blocked
and unsuccessful leaves. The caller can cap the total evaluation count. -/
@[expose] public def checkRuns (evaluate : List (Key × List Entry) → Decision Key Entry)
    (maxEntries : Nat) : Nat → List (Key × List Entry) → Option Nat
  | 0, _ => none
  | depth + 1, assignments =>
    match evaluate assignments with
    | .finished true => some 1
    | .finished false | .blocked => none
    | .choose key visible =>
      if visible.length ≤ maxEntries then
        ((permutations visible).mapM fun order =>
          checkRuns evaluate maxEntries depth ((key, order) :: assignments)).map
          fun runs => runs.sum + 1
      else none

/-- Each permitted child of a measured choice costs strictly less than the
parent, which also counts the evaluation that discovered the choice. -/
public theorem checkRuns_choice
    {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments key visible order runs}
    (counted : checkRuns evaluate maxEntries (depth + 1) assignments = some runs)
    (request : evaluate assignments = .choose key visible)
    (ordering : visible.Perm order) :
    ∃ child < runs, checkRuns evaluate maxEntries depth ((key, order) :: assignments) = some child := by
  by_cases size : visible.length ≤ maxEntries
  · simp only [checkRuns, request, size, ite_true] at counted
    cases obtained : (permutations visible).mapM (fun order =>
        checkRuns evaluate maxEntries depth ((key, order) :: assignments)) with
    | none => simp [obtained] at counted
    | some costs =>
      have total : costs.sum + 1 = runs := by simpa [obtained] using counted
      obtain ⟨child, bound, ran⟩ := sumRuns_member (by rw [obtained]; rfl)
        (mem_permutations_iff.mpr ordering)
      exact ⟨child, total ▸ Nat.lt_succ_of_le bound, ran⟩
  · simp [checkRuns, request, size] at counted

/-- A measured search includes every child of each reachable choice node.
Counting attempts cannot turn a failed universal search into success. -/
public theorem checkRuns_sound
    {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments runs}
    (counted : checkRuns evaluate maxEntries depth assignments = some runs) :
    check evaluate maxEntries depth assignments = true := by
  induction depth generalizing assignments runs with
  | zero => simp [checkRuns] at counted
  | succ depth ih =>
    cases decision : evaluate assignments with
    | finished success =>
      cases success <;> simp [checkRuns, check, decision] at counted ⊢
    | blocked => simp [checkRuns, decision] at counted
    | choose key visible =>
      by_cases size : visible.length ≤ maxEntries
      · simp only [check, decision, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨size, List.all_eq_true.mpr fun order member => ?_⟩
        obtain ⟨child, _, checked⟩ :=
          checkRuns_choice counted decision (mem_permutations_iff.mp member)
        exact ih checked
      · simp [checkRuns, decision, size] at counted

/-- A single permitted assignment consumes one unit of search depth. -/
public theorem check_choice {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments key visible order}
    (checked : check evaluate maxEntries (depth + 1) assignments = true)
    (request : evaluate assignments = .choose key visible)
    (ordering : visible.Perm order) :
    check evaluate maxEntries depth ((key, order) :: assignments) = true := by
  simp only [check, request, Bool.and_eq_true] at checked
  exact all_sound checked.2 ordering

/-- A choice trace records successive requests and assignments. -/
public inductive Trace
    (evaluate : List (Key × List Entry) → Decision Key Entry) :
    List (Key × List Entry) → Nat → List (Key × List Entry) → Prop
  | empty (assignments) : Trace evaluate assignments 0 assignments
  | choose {assignments key visible order steps last}
      (request : evaluate assignments = .choose key visible)
      (ordering : visible.Perm order)
      (rest : Trace evaluate ((key, order) :: assignments) steps last) :
      Trace evaluate assignments (steps + 1) last

/-- Every permitted trace leaves a positive depth and a successful residual
check. In particular, a successful check excludes infinite choice sequences. -/
public theorem check_trace {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments steps last}
    (checked : check evaluate maxEntries depth assignments = true)
    (trace : Trace evaluate assignments steps last) :
    steps < depth ∧ check evaluate maxEntries (depth - steps) last = true := by
  induction trace generalizing depth with
  | empty =>
    cases depth with
    | zero => simp [check] at checked
    | succ depth => exact ⟨Nat.zero_lt_succ _, checked⟩
  | choose request ordering rest ih =>
    cases depth with
    | zero => simp [check] at checked
    | succ depth =>
      obtain ⟨bound, remaining⟩ := ih (check_choice checked request ordering)
      exact ⟨Nat.succ_lt_succ bound, by simpa only [Nat.succ_sub_succ_eq_sub] using remaining⟩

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
    | succ depth => exact ih (check_choice checked request ordering)

/-- A successful check also supplies a terminating resolution, so its
universal guarantee is never vacuous due to an empty search. -/
public theorem check_resolves {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments}
    (checked : check evaluate maxEntries depth assignments = true) :
    Resolution evaluate assignments true := by
  induction depth generalizing assignments with
  | zero => simp [check] at checked
  | succ depth ih =>
    cases decision : evaluate assignments with
    | finished success =>
      have equal : success = true := by simpa [check, decision] using checked
      subst success
      exact .finished decision
    | blocked => simp [check, decision] at checked
    | choose key visible =>
      exact .choose decision (.refl visible) (ih (check_choice checked decision (.refl visible)))

/-- Limit both the depth and total number of evaluations. The depth limit
ensures that counting also terminates when an evaluator keeps asking for orders. -/
@[expose] public def checkWithin
    (evaluate : List (Key × List Entry) → Decision Key Entry)
    (maxEntries budget : Nat) (assignments : List (Key × List Entry)) : Bool :=
  match checkRuns evaluate maxEntries budget assignments with
  | some runs => runs ≤ budget
  | none => false

/-- A bounded success admits a measured search within budget and satisfies
the same universal decision as the reference checker. -/
public theorem checkWithin_sound
    {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries budget assignments}
    (checked : checkWithin evaluate maxEntries budget assignments = true) :
    ∃ runs ≤ budget, checkRuns evaluate maxEntries budget assignments = some runs ∧
      check evaluate maxEntries budget assignments = true := by
  cases counted : checkRuns evaluate maxEntries budget assignments with
  | none => simp [checkWithin, counted] at checked
  | some runs =>
    exact ⟨runs, by simpa [checkWithin, counted] using checked, rfl, checkRuns_sound counted⟩

/-- Evaluate the implication using the same assignments for the precondition
and expectation. An undecided precondition never discharges the law. -/
@[expose] public def conditional
    (require expect : List (Key × List Entry) → Decision Key Entry)
    (assignments : List (Key × List Entry)) : Decision Key Entry :=
  match require assignments with
  | .finished false => .finished true
  | .finished true => expect assignments
  | .blocked => .blocked
  | .choose key visible => .choose key visible

/-- If the conditional check succeeds, any reached assignment satisfying the
precondition must have a true expectation whenever it finishes. -/
public theorem conditional_sound
    {require expect : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments steps last success}
    (checked : check (conditional require expect) maxEntries depth assignments = true)
    (trace : Trace (conditional require expect) assignments steps last)
    (precondition : require last = .finished true)
    (expectation : expect last = .finished success) : success = true := by
  apply check_sound (check_trace checked trace).2
  exact .finished (by simp only [conditional, precondition, expectation])

/-- Successful checking cannot reach a blocked decision. -/
public theorem check_not_blocked
    {evaluate : List (Key × List Entry) → Decision Key Entry}
    {maxEntries depth assignments steps last}
    (checked : check evaluate maxEntries depth assignments = true)
    (trace : Trace evaluate assignments steps last) : evaluate last ≠ .blocked := by
  intro blocked
  have residual := (check_trace checked trace).2
  cases remaining : depth - steps <;> simp [check, remaining, blocked] at residual

end Lynx.Shen.MapPermutation
