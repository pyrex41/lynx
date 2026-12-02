module

public import Lynx.Term

public section

namespace Erlang.lists
open Lynx

/-- Reverse a proper list onto an arbitrary tail, or raise `badarg`. -/
@[expose] def «reverse/2» : Term → Term → Except Exception Term
  | .nil, tail => .ok tail
  | .cons head rest, tail => «reverse/2» rest (.cons head tail)
  | _, _ => .error (.error (.atom "badarg"))

/-- Test membership by exact equality, returning at the first match. Reaching an
improper tail or a non-list raises `badarg`. -/
@[expose] def «member/2» : Term → Term → Except Exception Term
  | _, .nil => .ok Term.false
  | element, .cons head tail =>
    if Term.equalExact (Term.fuel element head) element head then .ok Term.true else «member/2» element tail
  | _, _ => .error (.error (.atom "badarg"))

/-- The first tuple whose element at a position compares equal to a key, or
`false`. Elements that are not tuples, or are shorter, are skipped. OTP's 64-bit
BEAM requires a positive small-integer position. -/
@[expose] def «keyfind/3» (key position : Term) : Term → Except Exception Term
  | .nil => match position with
    | .integer index => if 1 ≤ index ∧ index < 2 ^ 59 then .ok Term.false else .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | .cons head tail =>
    match position with
    | .integer index =>
      if 1 ≤ index ∧ index < 2 ^ 59 then
      match head with
      | .tuple elements =>
        match elements[index.toNat - 1]? with
        | some element =>
          -- The small-integer key path in OTP compares a float field against
          -- the key rounded to binary64. Reversing the operands can differ.
          let comparisonKey :=
            match key, element with
            | .integer n, .float _ =>
              if -(2 ^ 59) ≤ n ∧ n < 2 ^ 59 then
                ((Term.FiniteFloat.ofInt n).map Term.float).getD key
              else key
            | _, _ => key
          if Term.equal (Term.fuel element comparisonKey) element comparisonKey then .ok head
          else «keyfind/3» key position tail
        | none => «keyfind/3» key position tail
      | _ => «keyfind/3» key position tail
      else .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- Whether `keyfind/3` finds a tuple, raising as it does. -/
@[expose] def «keymember/3» (key position list : Term) : Except Exception Term :=
  match «keyfind/3» key position list with
  | .ok (.tuple _) => .ok Term.true
  | result => result

end Erlang.lists
