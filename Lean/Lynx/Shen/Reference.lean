module

public import Lynx.Term

import Lynx.Shen.IntegerSign

/-! Small kernel-checked facts intended for the pure Shen certificate checker.

These are kept under `Lynx.Shen` until the executable certificate judgments
have a settled Lean representation. -/

namespace Lynx.Shen

/-- A structural list case split over an arbitrary Erlang term. The cons case
gets an induction hypothesis for its tail, while every non-list constructor is
handled by the complement case. -/
@[elab_as_elim] public theorem termListInduct {motive : Term → Prop} (term : Term)
    (nil : motive .nil)
    (cons : ∀ head tail, motive tail → motive (.cons head tail))
    (other : ∀ value, (value ≠ .nil) → (∀ head tail, value ≠ .cons head tail) → motive value) :
    motive term := by
  induction term using Term.induct with
  | nil => exact nil
  | cons head tail _ ihTail => exact cons head tail ihTail
  | integer value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | float value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | atom value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | reference value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | function external module name arity captures ih =>
      exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | pid value => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | tuple values ih => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | map entries ih => exact other _ (by intro h; cases h) (by intros; intro h; cases h)
  | bitstring bytes lastBits valid => exact other _ (by intro h; cases h) (by intros; intro h; cases h)

/-- Outcomes of symbolic evaluation keep successful returns distinct from
blocked evaluation. A blocked result records lack of a decision, not an Erlang
exception and not a successful return. -/
public inductive Evaluation (α : Type) where
  | returned (value : α)
  | blocked (reason : String)
  deriving Repr, DecidableEq

/-- Whether symbolic evaluation returned a value. -/
@[expose] public def Evaluation.didReturn : Evaluation α → Bool
  | .returned _ => true
  | .blocked _ => false

@[simp] public theorem Evaluation.didReturn_returned (value : α) :
    (Evaluation.returned value).didReturn = true := rfl

@[simp] public theorem Evaluation.didReturn_blocked {α : Type} (reason : String) :
    (Evaluation.blocked reason : Evaluation α).didReturn = false := rfl

/-- A positive return test exposes the returned value. -/
public theorem Evaluation.returned_of_didReturn {result : Evaluation α}
    (returned : result.didReturn = true) : ∃ value, result = .returned value := by
  cases result with
  | returned value => exact ⟨value, rfl⟩
  | blocked reason => simp [Evaluation.didReturn] at returned

/-- A blocked evaluation cannot be mistaken for a returned value. -/
public theorem Evaluation.blocked_didReturn_false {α : Type} (reason : String) :
    (Evaluation.blocked reason : Evaluation α).didReturn ≠ true := by
  simp [Evaluation.didReturn]

/-- An atom represents a claim that a specific call successfully returns a
specific value. The interpretation supplies the call semantics. -/
public inductive ReturnGoal (Atom : Type) where
  | returns (claim : Atom)
  | implies (premise conclusion : ReturnGoal Atom)
  | both (left right : ReturnGoal Atom)
  | allTerms (body : Term → ReturnGoal Atom)
  | someTerm (body : Term → ReturnGoal Atom)
  | allIntegers (body : Int → ReturnGoal Atom)
  | allNonnegativeIntegers (body : Int → ReturnGoal Atom)
  | someInteger (body : Int → ReturnGoal Atom)

@[expose] public def ReturnGoal.Holds (returns : Atom → Prop) : ReturnGoal Atom → Prop
  | .returns claim => returns claim
  | .implies premise conclusion => premise.Holds returns → conclusion.Holds returns
  | .both left right => left.Holds returns ∧ right.Holds returns
  | .allTerms body => ∀ value, (body value).Holds returns
  | .someTerm body => ∃ value, (body value).Holds returns
  | .allIntegers body => ∀ value, (body value).Holds returns
  | .allNonnegativeIntegers body => ∀ value, 0 ≤ value → (body value).Holds returns
  | .someInteger body => ∃ value, (body value).Holds returns

/-- Derivation rules for the scoped return judgment. The evaluator may
establish only an approved atomic return claim. -/
public inductive ReturnProof {Atom : Type} (evaluates : Atom → Prop) :
    List (ReturnGoal Atom) → ReturnGoal Atom → Prop where
  | hypothesis : goal ∈ context → ReturnProof evaluates context goal
  | intro : ReturnProof evaluates (premise :: context) conclusion →
      ReturnProof evaluates context (.implies premise conclusion)
  | apply : ReturnProof evaluates context (.implies premise conclusion) →
      ReturnProof evaluates context premise → ReturnProof evaluates context conclusion
  | bothIntro : ReturnProof evaluates context left → ReturnProof evaluates context right →
      ReturnProof evaluates context (.both left right)
  | bothLeft : ReturnProof evaluates context (.both left right) → ReturnProof evaluates context left
  | bothRight : ReturnProof evaluates context (.both left right) → ReturnProof evaluates context right
  | allTermsIntro : (∀ value, ReturnProof evaluates context (body value)) →
      ReturnProof evaluates context (.allTerms body)
  | allTermsElim : ReturnProof evaluates context (.allTerms body) →
      ReturnProof evaluates context (body value)
  | someTermIntro : ReturnProof evaluates context (body value) →
      ReturnProof evaluates context (.someTerm body)
  | someTermElim : ReturnProof evaluates context (.someTerm body) →
      (∀ value, ReturnProof evaluates (body value :: context) goal) →
      ReturnProof evaluates context goal
  | allIntegersIntro : (∀ value, ReturnProof evaluates context (body value)) →
      ReturnProof evaluates context (.allIntegers body)
  | allIntegersElim : ReturnProof evaluates context (.allIntegers body) →
      ReturnProof evaluates context (body value)
  | allNonnegativeIntegersIntro :
      (∀ value, 0 ≤ value → ReturnProof evaluates context (body value)) →
      ReturnProof evaluates context (.allNonnegativeIntegers body)
  | allNonnegativeIntegersElim : 0 ≤ value →
      ReturnProof evaluates context (.allNonnegativeIntegers body) →
      ReturnProof evaluates context (body value)
  | someIntegerIntro : ReturnProof evaluates context (body value) →
      ReturnProof evaluates context (.someInteger body)
  | someIntegerElim : ReturnProof evaluates context (.someInteger body) →
      (∀ value, ReturnProof evaluates (body value :: context) goal) →
      ReturnProof evaluates context goal
  | evaluate : evaluates claim → ReturnProof evaluates context (.returns claim)

/-- Every checked derivation preserves truth under sound atomic evaluation
and the assumptions in its own context. -/
public theorem ReturnProof.sound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : ReturnGoal Atom}
    (proof : ReturnProof evaluates context goal)
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) : goal.Holds returns := by
  induction proof with
  | hypothesis member => exact assumptions _ member
  | intro _ ih =>
      intro premise
      apply ih
      intro goal member
      rcases List.mem_cons.mp member with rfl | member
      · exact premise
      · exact assumptions _ member
  | apply _ _ ihFunction ihArgument => exact ihFunction assumptions (ihArgument assumptions)
  | bothIntro _ _ ihLeft ihRight => exact ⟨ihLeft assumptions, ihRight assumptions⟩
  | bothLeft _ ih => exact (ih assumptions).1
  | bothRight _ ih => exact (ih assumptions).2
  | allTermsIntro _ ih => exact fun value => ih value assumptions
  | allTermsElim _ ih => exact ih assumptions _
  | someTermIntro _ ih => exact ⟨_, ih assumptions⟩
  | someTermElim _ _ ihWitness ihBody =>
      obtain ⟨value, witness⟩ := ihWitness assumptions
      apply ihBody value
      intro premise member
      rcases List.mem_cons.mp member with rfl | member
      · exact witness
      · exact assumptions _ member
  | allIntegersIntro _ ih => exact fun value => ih value assumptions
  | allIntegersElim _ ih => exact ih assumptions _
  | allNonnegativeIntegersIntro _ ih => exact fun value nonnegative => ih value nonnegative assumptions
  | allNonnegativeIntegersElim nonnegative _ ih => exact ih assumptions _ nonnegative
  | someIntegerIntro _ ih => exact ⟨_, ih assumptions⟩
  | someIntegerElim _ _ ihWitness ihBody =>
      obtain ⟨value, witness⟩ := ihWitness assumptions
      apply ihBody value
      intro premise member
      rcases List.mem_cons.mp member with rfl | member
      · exact witness
      · exact assumptions _ member
  | evaluate evaluated => exact evaluationSound _ evaluated

/-- A sequence of universal instantiations relates the original proposition
to the exact final proposition. Each constructor consumes one typed witness. -/
public inductive ReturnGoal.Specializes {Atom : Type} : ReturnGoal Atom → ReturnGoal Atom → Prop where
  | done : Specializes goal goal
  | term (value : Term) : Specializes (body value) goal → Specializes (.allTerms body) goal
  | integer (value : Int) : Specializes (body value) goal → Specializes (.allIntegers body) goal
  | nonnegative (value : Int) : 0 ≤ value →
      Specializes (body value) goal → Specializes (.allNonnegativeIntegers body) goal

/-- Batched universal elimination is derivable from the individual rules. -/
public theorem ReturnGoal.Specializes.derive {Atom : Type} {evaluates : Atom → Prop}
    {context : List (ReturnGoal Atom)} {source goal : ReturnGoal Atom}
    (specialization : source.Specializes goal) (proof : ReturnProof evaluates context source) :
    ReturnProof evaluates context goal := by
  induction specialization with
  | done => exact proof
  | term value _ ih => exact ih (.allTermsElim (value := value) proof)
  | integer value _ ih => exact ih (.allIntegersElim (value := value) proof)
  | nonnegative _ nonnegative _ ih => exact ih (.allNonnegativeIntegersElim nonnegative proof)

/-- Soundness of the two-base-case induction rule, with earlier return
propositions in scope only in the recursive branch. -/
public theorem ReturnProof.nonnegativeInductionFromTwoSound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : Int → ReturnGoal Atom}
    (zero : ReturnProof evaluates context (goal 0))
    (one : ReturnProof evaluates context (goal 1))
    (step : ∀ index, 2 ≤ index →
      ReturnProof evaluates
        ((.allNonnegativeIntegers fun smaller =>
          if smaller < index then goal smaller else .implies (goal smaller) (goal smaller)) :: context)
        (goal index))
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    (ReturnGoal.allNonnegativeIntegers goal).Holds returns := by
  apply IntegerSign.nonnegativeInductionFromTwo (fun value => (goal value).Holds returns)
  · exact zero.sound evaluationSound assumptions
  · exact one.sound evaluationSound assumptions
  · intro index atLeast earlier
    apply (step index atLeast).sound evaluationSound
    intro premise member
    rcases List.mem_cons.mp member with rfl | member
    · intro smaller nonnegative
      by_cases less : smaller < index
      · simp only [ite_eq_left less]
        have indexSub : index - (index - smaller) = smaller := by omega
        simpa only [indexSub] using earlier (index - smaller) (by omega) (by omega)
      · simpa only [ite_eq_right less, ReturnGoal.Holds] using (id : (goal smaller).Holds returns → (goal smaller).Holds returns)
    · exact assumptions premise member

/-- A certificate may assume the tail goal in the cons branch. All other
branches are proved in the original context. -/
public theorem ReturnProof.listInductionSound {Atom : Type} {evaluates returns : Atom → Prop}
    {context : List (ReturnGoal Atom)} {goal : Term → ReturnGoal Atom}
    (term : Term)
    (nil : ReturnProof evaluates context (goal .nil))
    (cons : ∀ head tail, ReturnProof evaluates (goal tail :: context) (goal (.cons head tail)))
    (other : ∀ value, value ≠ .nil → (∀ head tail, value ≠ .cons head tail) →
      ReturnProof evaluates context (goal value))
    (evaluationSound : ∀ claim, evaluates claim → returns claim)
    (assumptions : ∀ premise ∈ context, premise.Holds returns) :
    (goal term).Holds returns :=
  termListInduct term
    (nil.sound evaluationSound assumptions)
    (fun head tail ih =>
      (cons head tail).sound evaluationSound (by
        intro premise member
        rcases List.mem_cons.mp member with rfl | member
        · exact ih
        · exact assumptions premise member))
    (fun value notNil notCons => (other value notNil notCons).sound evaluationSound assumptions)

/-- The evaluator can reuse the first checked fact for the exact call key.
Keys include the resolved module, function, and complete argument list. -/
@[expose] public def lookupReturnFact [DecidableEq Key] (key : Key) :
    List (Key × Value) → Option Value
  | [] => none
  | (call, value) :: more => if call = key then some value else lookupReturnFact key more

/-- A successful lookup can only return a fact from the supplied scope. -/
public theorem lookupReturnFact_sound {Key Value : Type} [DecidableEq Key]
    {returns : Key → Value → Prop} {key : Key} {value : Value}
    {facts : List (Key × Value)}
    (valid : ∀ fact ∈ facts, returns fact.1 fact.2)
    (found : lookupReturnFact key facts = some value) : returns key value := by
  induction facts with
  | nil => simp [lookupReturnFact] at found
  | cons fact facts ih =>
      obtain ⟨call, result⟩ := fact
      by_cases same : call = key
      · subst call
        simp [lookupReturnFact] at found
        subst result
        exact valid (key, value) (List.mem_cons_self ..)
      · apply ih
        · intro fact member
          exact valid fact (List.mem_cons_of_mem _ member)
        · simpa [lookupReturnFact, same] using found

/-- Symbolic integer expressions used by the return normalizer. -/
public inductive IntegerExpression where
  | literal (value : Int)
  | variable (name : String)
  | add (left right : IntegerExpression)

@[expose] public def IntegerExpression.denote (env : String → Int) : IntegerExpression → Int
  | .literal value => value
  | .variable name => env name
  | .add left right => left.denote env + right.denote env

/-- Fold integer literals and associate nested additions to the right. -/
@[expose] public def IntegerExpression.normalizeAdd :
    IntegerExpression → IntegerExpression → IntegerExpression
  | .literal 0, right => right
  | left, .literal 0 => left
  | .add a b, right => normalizeAdd a (normalizeAdd b right)
  | .literal a, .literal b => .literal (a + b)
  | left, right => .add left right
termination_by structural left _ => left

public theorem IntegerExpression.normalizeAdd_sound (env : String → Int)
    (left right : IntegerExpression) :
    (left.normalizeAdd right).denote env = left.denote env + right.denote env := by
  fun_induction normalizeAdd left right <;> simp_all [denote, Int.add_assoc]

/-- A normalized symbolic integer still denotes the same integer under every
assignment. Typing and scope checking precede normalization in the checker. -/
@[expose] public def IntegerExpression.normalize : IntegerExpression → IntegerExpression
  | .add left right => normalizeAdd left.normalize right.normalize
  | other => other

public theorem IntegerExpression.normalize_sound (env : String → Int)
    (term : IntegerExpression) : term.normalize.denote env = term.denote env := by
  induction term <;> simp_all [normalize, denote, normalizeAdd_sound]

end Lynx.Shen
