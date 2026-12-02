import LynxTest.ProofAudit
import Lynx.Shen.Reference
import Lynx.Shen.MapEntries
import Lynx.Shen.ClosedCallbacks
import Lynx.Shen.ApplyMapList
import Lynx.Modules.Erlang.maps

namespace LynxTest.Shen

open Lynx

theorem term_list_induct_all (term : Term) : True :=
  @Lynx.Shen.termListInduct (fun _ => True) term trivial (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)

example (result : Lynx.Shen.Evaluation Term) (didReturn : result.didReturn = true) :
    ∃ value, result = .returned value :=
  Lynx.Shen.Evaluation.returned_of_didReturn didReturn

example (reason : String) :
    (Lynx.Shen.Evaluation.blocked reason : Lynx.Shen.Evaluation Term).didReturn = false := rfl

example (left right : Lynx.Shen.ReturnGoal Term) :
    Lynx.Shen.ReturnProof (fun _ => False) [] (.implies (.both left right) (.both right left)) :=
  .intro (.bothIntro (.bothRight (.hypothesis (List.mem_cons_self ..)))
    (.bothLeft (.hypothesis (List.mem_cons_self ..))))

example (body : Int → Lynx.Shen.ReturnGoal Term) :
    Lynx.Shen.ReturnProof (fun _ => False) []
      (.implies (.allIntegers body) (.someInteger body)) :=
  .intro (.someIntegerIntro (value := 0)
    (.allIntegersElim (.hypothesis (List.mem_cons_self ..))))

example (body : Term → Lynx.Shen.ReturnGoal Term) :
    Lynx.Shen.ReturnProof (fun _ => False) []
      (.implies (.allTerms body) (.someTerm body)) :=
  .intro (.someTermIntro (value := .nil)
    (.allTermsElim (.hypothesis (List.mem_cons_self ..))))

example : ([1, 2, 1] : List Nat).Perm [2, 1, 1] :=
  Lynx.Shen.MapPermutation.mem_permutations_iff.mp (by decide +kernel)

example : ([1, 2, 1] : List Nat).Perm [2, 1, 2] → False := by
  intro ordering
  have member := Lynx.Shen.MapPermutation.mem_permutations_iff.mpr ordering
  exact (by decide +kernel : [2, 1, 2] ∉ Lynx.Shen.MapPermutation.permutations [1, 2, 1]) member

private def addEntry (total value : Nat) : Except Unit Nat := .ok (total + value)

example : [1, 2].foldlM addEntry 0 = [2, 1].foldlM addEntry 0 := by
  apply Lynx.Shen.MapPermutation.foldlM_permutation addEntry (List.Perm.swap 2 1 [])
  intro a _ b _ total
  change (Except.ok (total + a + b) : Except Unit Nat) = .ok (total + b + a)
  rw [Nat.add_right_comm]

private def dynamicMapOrder (reject : Bool) :
    List (Nat × List Nat) → Lynx.Shen.MapPermutation.Decision Nat Nat
  | [] => .choose 0 [1, 2]
  | [(_, first :: _)] => .choose first [first, first + 1]
  | [(key, picked :: _), _] => .finished (!(reject && key == 2 && picked == 3))
  | _ => .finished false

example : Lynx.Shen.MapPermutation.check (dynamicMapOrder false) 2 3 [] = true := by decide +kernel
example : Lynx.Shen.MapPermutation.check (dynamicMapOrder true) 2 3 [] = false := by decide +kernel
example : Lynx.Shen.MapPermutation.check (dynamicMapOrder false) 2 2 [] = false := by decide +kernel
example : Lynx.Shen.MapPermutation.check (dynamicMapOrder false) 1 3 [] = false := by decide +kernel

example : Lynx.Shen.MapPermutation.checkRuns (dynamicMapOrder false) 2 3 [] = some 7 := by
  decide +kernel
example : Lynx.Shen.MapPermutation.checkRuns (dynamicMapOrder true) 2 3 [] = none := by
  decide +kernel

example : Lynx.Shen.MapPermutation.checkWithin (dynamicMapOrder false) 2 7 [] = true := by
  decide +kernel
example : Lynx.Shen.MapPermutation.checkWithin (dynamicMapOrder false) 2 6 [] = false := by
  decide +kernel

private def requiresFirstOrder : List (Nat × List Nat) →
    Lynx.Shen.MapPermutation.Decision Nat Nat
  | [] => .choose 0 [1, 2]
  | [(0, first :: _)] => .finished (first == 1)
  | _ => .blocked

private def expectsFirstOrder : List (Nat × List Nat) →
    Lynx.Shen.MapPermutation.Decision Nat Nat
  | [(0, first :: _)] => .finished (first == 1)
  | _ => .blocked

example : Lynx.Shen.MapPermutation.check
    (Lynx.Shen.MapPermutation.conditional requiresFirstOrder expectsFirstOrder) 2 2 [] = true := by
  decide +kernel
example : Lynx.Shen.MapPermutation.check
    (Lynx.Shen.MapPermutation.conditional requiresFirstOrder (fun _ => .finished false))
    2 2 [] = false := by decide +kernel
example : Lynx.Shen.MapPermutation.check
    (Lynx.Shen.MapPermutation.conditional (fun _ => .blocked) expectsFirstOrder)
    2 2 [] = false := by decide +kernel

private def mapBindings : List (Term × Term) :=
  [(.atom "a", .integer 1), (.atom "b", .integer 2)]

example : (Term.mapEntries mapBindings).length == 2 :=
  Lynx.Shen.MapEntries.check_enumeration (entries := mapBindings)
    (property := fun order => order.length == 2) (by decide +kernel) (by decide +kernel)

private def shadowedMapBindings : List (Term × Term) :=
  mapBindings ++ [(.atom "a", .integer 9)]

example : mapBindings.Perm (Term.mapEntries shadowedMapBindings) := by
  apply Lynx.Shen.MapEntries.visible_permutation
  · decide +kernel
  · intro binding member
    exact List.mem_append_left _ member
  · intro key
    simp only [mapBindings, shadowedMapBindings, List.cons_append, List.nil_append]
    simp only [Term.mapLookup, List.find?_cons]
    split <;> simp_all
  · intro a ma b mb
    simp only [shadowedMapBindings, mapBindings, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;>
      intro hit <;> first | rfl | (exfalso; revert hit; decide +kernel)

example : ∃ values, Erlang.maps.«values/1» (.map shadowedMapBindings) =
    .ok (Term.list values) ∧ (values.length == 2) = true := by
  refine ⟨(Term.mapEntries shadowedMapBindings).map Prod.snd, rfl, ?_⟩
  exact Lynx.Shen.MapEntries.check_values (entries := shadowedMapBindings)
    (property := fun values => values.length == 2) (by decide +kernel)

private def identityCallback : Lynx.Shen.ClosedCallbacks.Callback :=
  ⟨false, "higher_order", "identity", 1⟩

private def wrapCallback : Lynx.Shen.ClosedCallbacks.Callback :=
  ⟨false, "higher_order", "wrap", 1⟩

example (callback : Term)
    (member : Erlang.lists.«member/2» callback
      (Term.list [identityCallback.term, wrapCallback.term]) = .ok Term.true) :
    callback = identityCallback.term ∨ callback = wrapCallback.term := by
  apply Lynx.Shen.ClosedCallbacks.cases_sound callback [identityCallback, wrapCallback] member
  intro candidate included
  simp only [List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

example (callback input : Term)
    (precondition : Lynx.Shen.ApplyMapList.OriginalRequires callback input) :
    Lynx.Shen.ApplyMapList.OriginalExpectation callback input :=
  Lynx.Shen.ApplyMapList.originalLaw_sound callback input precondition

end LynxTest.Shen

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.Reference
  LynxTest.ProofAudit.checkModule `Lynx.Shen.MapPermutation #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkModule `Lynx.Shen.MapEntries
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ClosedCallbacks
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ApplyMapList
  LynxTest.ProofAudit.checkModule `LynxTest.Shen
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.termListInduct #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.Evaluation.returned_of_didReturn #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnProof.sound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnProof.nonnegativeInductionFromTwoSound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnGoal.Specializes.derive
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnProof.listInductionSound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.lookupReturnFact_sound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerExpression.normalize_sound #[``propext, ``Quot.sound]
  -- Exact membership reaches Term.compareExact_eq_closed_function, whose
  -- existing comparison proof uses Classical.choice for the recursive Term.
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ApplyMapList.originalLaw_sound
    #[``propext, ``Classical.choice, ``Quot.sound]
