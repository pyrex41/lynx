import LynxTest.ProofAudit
import Lynx.Shen.Reference
import Lynx.Shen.MapPermutation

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

end LynxTest.Shen

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.Reference
  LynxTest.ProofAudit.checkModule `Lynx.Shen.MapPermutation #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkModule `LynxTest.Shen
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.termListInduct #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.Evaluation.returned_of_didReturn #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnProof.sound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ReturnProof.listInductionSound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.lookupReturnFact_sound #[``propext, ``Quot.sound]
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.IntegerExpression.normalize_sound #[``propext, ``Quot.sound]
