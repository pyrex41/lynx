import Std

/-!
A standalone model of a finite certificate language, not a theorem about Shen
or about generated code. A sealed leaf is an external claim, justified only
by the explicitly supplied contract between its validator and admissibility.
-/

namespace ShenSequentFragment

inductive Formula where
  | atom : Nat → Formula
  | imp : Formula → Formula → Formula
  | conj : Formula → Formula → Formula
  deriving DecidableEq, Repr

inductive Certificate where
  | assumption
  | there : Certificate → Certificate
  | impIntro : Certificate → Certificate
  | conjIntro : Certificate → Certificate → Certificate
  | sealed : Nat → Certificate
  deriving Repr

abbrev Context := List Formula
abbrev Validator := Nat → Context → Formula → Bool
abbrev Admissible := Nat → Context → Formula → Prop

def check (validate : Validator) : Context → Formula → Certificate → Bool
  | B :: _, A, .assumption => decide (A = B)
  | [], _, .assumption => false
  | _ :: Γ, A, .there p => check validate Γ A p
  | [], _, .there _ => false
  | Γ, .imp A B, .impIntro p => check validate (A :: Γ) B p
  | _, _, .impIntro _ => false
  | Γ, .conj A B, .conjIntro p q =>
      check validate Γ A p && check validate Γ B q
  | _, _, .conjIntro _ _ => false
  | Γ, A, .sealed s => validate s Γ A

inductive Derivation (admissible : Admissible) : Context → Formula → Certificate → Prop where
  | assumption : Derivation admissible (A :: Γ) A .assumption
  | there (h : Derivation admissible Γ A p) : Derivation admissible (B :: Γ) A (.there p)
  | impIntro (h : Derivation admissible (A :: Γ) B p) :
      Derivation admissible Γ (.imp A B) (.impIntro p)
  | conjIntro (h₁ : Derivation admissible Γ A p)
      (h₂ : Derivation admissible Γ B q) :
      Derivation admissible Γ (.conj A B) (.conjIntro p q)
  | sealed (h : admissible s Γ A) : Derivation admissible Γ A (.sealed s)

theorem check_iff_derivation (validate : Validator) (admissible : Admissible)
    (seal_contract : ∀ s Γ A, validate s Γ A = true ↔ admissible s Γ A)
    (Γ : Context) (A : Formula) (p : Certificate) :
    check validate Γ A p = true ↔ Derivation admissible Γ A p := by
  induction p generalizing Γ A with
  | assumption =>
      cases Γ with
      | nil =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | cons B Γ =>
          simp only [check, decide_eq_true_eq]
          constructor
          · rintro rfl
            exact Derivation.assumption
          · intro h
            cases h
            rfl
  | there p ih =>
      cases Γ with
      | nil =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | cons B Γ =>
          simp only [check, ih]
          constructor
          · exact Derivation.there
          · intro h
            cases h with
            | there h => exact h
  | impIntro p ih =>
      cases A with
      | atom n =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | conj a b =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | imp a b =>
          simp only [check, ih]
          constructor
          · exact Derivation.impIntro
          · intro h
            cases h with
            | impIntro h => exact h
  | conjIntro p q ihp ihq =>
      cases A with
      | atom n =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | imp a b =>
          simp only [check, Bool.false_eq_true, false_iff]
          intro h
          cases h
      | conj a b =>
          simp only [check, Bool.and_eq_true, ihp, ihq]
          constructor
          · rintro ⟨hp, hq⟩
            exact Derivation.conjIntro hp hq
          · intro h
            cases h with
            | conjIntro hp hq => exact ⟨hp, hq⟩
  | sealed s =>
      rw [check, seal_contract]
      constructor
      · exact Derivation.sealed
      · intro h
        cases h with
        | sealed h => exact h

def rejectSeals : Validator := fun _ _ _ => false

def Formula.holds (interpret : Nat → Prop) : Formula → Prop
  | .atom n => interpret n
  | .imp a b => a.holds interpret → b.holds interpret
  | .conj a b => a.holds interpret ∧ b.holds interpret

def Context.holds (interpret : Nat → Prop) (Γ : Context) : Prop :=
  ∀ A ∈ Γ, A.holds interpret

private theorem Context.holds_cons {interpret : Nat → Prop} {Γ : Context} {A : Formula} :
    Context.holds interpret (A :: Γ) ↔ A.holds interpret ∧ Γ.holds interpret := by
  constructor
  · intro h
    exact ⟨h A (by simp), fun B member => h B (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨head, tail⟩ B member
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact tail B member

/-- Semantic soundness only requires accepted leaves to be sound. A leaf checker
    can reject valid entailments without compromising the logical fragment. -/
theorem check_sound (validate : Validator) (interpret : Nat → Prop)
    (seal_sound : ∀ s Γ A, validate s Γ A = true → Γ.holds interpret → A.holds interpret)
    (accepted : check validate Γ A p = true) (assumptions : Γ.holds interpret) :
    A.holds interpret := by
  have derives := (check_iff_derivation validate
    (fun s Γ A => validate s Γ A = true) (by intros; rfl) Γ A p).mp accepted
  clear accepted
  induction derives with
  | assumption => exact (Context.holds_cons.mp assumptions).1
  | there _ ih => exact ih (Context.holds_cons.mp assumptions).2
  | impIntro _ ih =>
      exact fun antecedent => ih (Context.holds_cons.mpr ⟨antecedent, assumptions⟩)
  | conjIntro _ _ ih₁ ih₂ => exact ⟨ih₁ assumptions, ih₂ assumptions⟩
  | sealed accepted => exact seal_sound _ _ _ accepted assumptions

/-- The source proof uses membership rather than positional hypotheses. Each
    leaf token stands for an exact source goal and the proof for that goal. -/
inductive SourceProof where
  | hypothesis
  | intro : SourceProof → SourceProof
  | both : SourceProof → SourceProof → SourceProof
  | leaf : Nat → SourceProof

def checkSource (validate : Validator) : Context → Formula → SourceProof → Bool
  | Γ, A, .hypothesis => decide (A ∈ Γ)
  | Γ, .imp A B, .intro p => checkSource validate (A :: Γ) B p
  | _, _, .intro _ => false
  | Γ, .conj A B, .both p q => checkSource validate Γ A p && checkSource validate Γ B q
  | _, _, .both _ _ => false
  | Γ, A, .leaf token => validate token Γ A

private def findHypothesis (goal : Formula) : Context → Certificate
  | [] => .assumption
  | head :: tail =>
      if goal = head then .assumption else .there (findHypothesis goal tail)

private theorem check_findHypothesis (validate : Validator) (A : Formula) (Γ : Context) :
    check validate Γ A (findHypothesis A Γ) = decide (A ∈ Γ) := by
  induction Γ with
  | nil => rfl
  | cons head tail ih =>
    by_cases h : A = head
    · simp [h, findHypothesis, check]
    · simp [h, findHypothesis, check, ih]

def elaborate : Context → Formula → SourceProof → Certificate
  | Γ, A, .hypothesis => findHypothesis A Γ
  | Γ, .imp A B, .intro p => .impIntro (elaborate (A :: Γ) B p)
  | _, _, .intro _ => .impIntro .assumption
  | Γ, .conj A B, .both p q => .conjIntro (elaborate Γ A p) (elaborate Γ B q)
  | _, _, .both _ _ => .conjIntro .assumption .assumption
  | _, _, .leaf token => .sealed token

/-- Positional lookup and logical elaboration preserve the decision, using
    the identical ordered context and goal every time a leaf is checked. -/
theorem check_elaborate (validate : Validator) (Γ : Context) (A : Formula) (p : SourceProof) :
    check validate Γ A (elaborate Γ A p) = checkSource validate Γ A p := by
  induction p generalizing Γ A with
  | hypothesis => simpa only [elaborate, checkSource] using check_findHypothesis validate A Γ
  | intro p ih => cases A <;> simp [elaborate, check, checkSource, ih]
  | both p q ihp ihq => cases A <;> simp [elaborate, check, checkSource, ihp, ihq]
  | leaf => simp [elaborate, check, checkSource]

/-- A byte rule may use closed checks provided it tests the whole range.
    This lemma separates the finite coverage argument from evaluator soundness. -/
theorem check_byte_range (test : Int → Bool) (valid : Int → Prop)
    (sound : ∀ n, test n = true → valid n)
    (checked : (List.range 256).all (fun n => test n) = true)
    (n : Int) (lo : 0 ≤ n) (hi : n < 256) : valid n := by
  have mem : n.toNat ∈ List.range 256 := List.mem_range.mpr (by omega)
  apply sound
  simpa only [Int.toNat_of_nonneg lo] using List.all_eq_true.mp checked _ mem

example : check rejectSeals [] (.imp (.atom 0) (.conj (.atom 0) (.atom 0)))
    (.impIntro (.conjIntro .assumption .assumption)) = true := by decide

example : check rejectSeals [] (.imp (.atom 0) (.imp (.atom 1) (.atom 0)))
    (.impIntro (.impIntro (.there .assumption))) = true := by decide

example : check rejectSeals [] (.imp (.atom 0) (.imp (.atom 1) (.atom 0)))
    (.impIntro (.impIntro .assumption)) = false := by decide

example : check rejectSeals [] (.imp (.atom 0) (.atom 1))
    (.impIntro .assumption) = false := by decide

example : check rejectSeals [] (.atom 0) (.sealed 0) = false := by decide

example : check rejectSeals [] (.atom 0) (.impIntro .assumption) = false := by decide

def exampleSeal : Validator := fun s Γ A =>
  decide (s = 7 ∧ Γ = [] ∧ A = .atom 3)

example : check exampleSeal [] (.atom 3) (.sealed 7) = true := by decide
example : check exampleSeal [.atom 0] (.atom 3) (.sealed 7) = false := by decide
example : check exampleSeal [] (.atom 4) (.sealed 7) = false := by decide

example : Derivation (fun s Γ A => s = 7 ∧ Γ = [] ∧ A = .atom 3)
    [] (.atom 3) (.sealed 7) := by
  apply (check_iff_derivation exampleSeal _ (by
    intro s Γ A
    simp [exampleSeal]) _ _ _).mp
  decide

#print axioms check_iff_derivation
#print axioms check_sound
#print axioms check_elaborate
#print axioms check_byte_range

end ShenSequentFragment
