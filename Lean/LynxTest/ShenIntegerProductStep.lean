import LynxTest.ProofAudit

/-!
An audit of a proposed *equational* rule, not a verification of `numeric.shen`.
The product constructor models only `[ev-var [integer-product Left Right]]`;
`fresh` models an ordinary opaque `[ev-var Name]`. In particular, no rule
inspects an opaque name or assumes that it denotes a product.

For integer-valued `Factor` and `Count`, the checker may fold an added or
subtracted copy of `Factor` into an explicitly represented product:

* `Factor + Factor * Count` ↦ `Factor * (Count + 1)`
* `Factor * Count - Factor` ↦ `Factor * (Count - 1)`

It may also accept the swapped product operands and additive order, after
checking syntactic identity of the repeated factor. The premise that all
operands denote integers must already be established: Erlang arithmetic on
other terms is not modeled by this audit. The rule is an equality rewrite,
not a fresh-variable binding or an inference from an unknown value.
-/
namespace LynxTest.ShenIntegerProductStep

inductive Expr where
  | fresh (name : Nat)
  | integer (value : Int)
  | add (left right : Expr)
  | sub (left right : Expr)
  | product (left right : Expr)

def denote (ρ : Nat → Int) : Expr → Int
  | .fresh n => ρ n
  | .integer n => n
  | .add a b => denote ρ a + denote ρ b
  | .sub a b => denote ρ a - denote ρ b
  | .product a b => denote ρ a * denote ρ b

/-- Both recursive steps, including either product orientation. -/
theorem repeated_factor (ρ : Nat → Int) (factor count : Expr) :
    denote ρ (.add factor (.product factor count)) =
        denote ρ (.product factor (.add count (.integer 1))) ∧
    denote ρ (.add (.product count factor) factor) =
        denote ρ (.product (.add count (.integer 1)) factor) ∧
    denote ρ (.sub (.product factor count) factor) =
        denote ρ (.product factor (.sub count (.integer 1))) ∧
    denote ρ (.sub (.product count factor) factor) =
        denote ρ (.product (.sub count (.integer 1)) factor) := by
  simp [denote, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.add_comm]

-- Distinct opaque variables may denote unrelated integers: no product may be
-- recovered from their names without an independently justified equation.
example : denote (fun n => if n = 0 then 2 else 7) (.fresh 1) ≠
    denote (fun n => if n = 0 then 2 else 7)
      (.product (.fresh 0) (.fresh 0)) := by decide

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``repeated_factor

end LynxTest.ShenIntegerProductStep
