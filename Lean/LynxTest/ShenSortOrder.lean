import Lynx.Term
import LynxTest.ProofAudit

namespace LynxTest.ShenSortOrder

open Lynx

def select (descending : Bool) (a b : Term) : Bool :=
  if descending then (Term.compare (Term.fuel a b) a b).isGT else (Term.compare (Term.fuel a b) a b).isLE

def order (descending : Bool) (a b : Term) : Bool :=
  if descending then (Term.compare (Term.fuel b a) b a).isLE else (Term.compare (Term.fuel a b) a b).isLE

theorem orderTrans (d : Bool) (a b c : Term) (ab : order d a b) (bc : order d b c) : order d a c := by
  cases d
  · exact Term.compare_isLE_trans ab bc
  · exact Term.compare_isLE_trans bc ab

theorem selectedOrder (d : Bool) (a b : Term) :
    (select d a b → order d a b) ∧ (¬select d a b → order d b a) := by
  have swapped := Term.compare_swap b a
  cases d <;> cases comparison : Term.compare (Term.fuel a b) a b <;>
    simp [order, select, swapped, comparison]

theorem reversedOrder (d : Bool) (xs : List Term) (sorted : xs.Pairwise (fun a b => order d a b)) :
    xs.reverse.Pairwise (fun a b => order (!d) a b) := by
  cases d <;> simpa only [List.pairwise_reverse, order, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true] using sorted

theorem mixedTie : let i : Term := .integer 1; let f : Term := .float ⟨false, 1023, 0⟩;
    (select false i f = true) ∧ (select true i f = false) ∧ order true i f ∧ order true f i ∧
      Term.compareExact (Term.fuel i f) i f = .lt := by cbv

theorem nestedProbe : let a : Term := .tuple #[.integer 1]; let b : Term := .tuple #[.float ⟨false, 1023, 0⟩];
    let c : Term := .tuple #[.integer 2]; order false a b ∧ order false b c ∧ order false a c ∧
      order true c a := by cbv

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``orderTrans
  LynxTest.ProofAudit.checkDeclaration ``selectedOrder
  LynxTest.ProofAudit.checkDeclaration ``reversedOrder
  LynxTest.ProofAudit.checkDeclaration ``mixedTie
  LynxTest.ProofAudit.checkDeclaration ``nestedProbe

end LynxTest.ShenSortOrder
