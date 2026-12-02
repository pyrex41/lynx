module

import Lynx.Modules.Erlang.lists
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Lists
open Lynx Erlang.lists

theorem reverse_empty (tail : Term) : «reverse/2» .nil tail = .ok tail := rfl

theorem reverse_onto_tail (a b tail : Term) :
    «reverse/2» (.cons a (.cons b .nil)) tail = .ok (.cons b (.cons a tail)) := by
  simp [«reverse/2»]

theorem reverse_improper (a tail : Term) :
    «reverse/2» (.cons a (.atom "improper")) tail = .error (.error (.atom "badarg")) := by
  simp [«reverse/2»]

theorem keymember_finds_tuples :
    «keymember/3» (.atom "b") (.integer 1)
        (.cons (.atom "skipped") (.cons (.tuple #[.atom "b", .integer 2]) .nil)) = .ok Term.true ∧
    «keymember/3» (.atom "c") (.integer 1) (.cons (.tuple #[.atom "a"]) .nil) = .ok Term.false ∧
    «keymember/3» (.atom "c") (.integer 0) .nil = .error (.error (.atom "badarg")) := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

theorem reverse_non_list (tail : Term) :
    «reverse/2» (.integer 1) tail = .error (.error (.atom "badarg")) := rfl

theorem member_found (a : Term) :
    «member/2» (.atom "b") (.cons a (.cons (.atom "b") (.atom "improper"))) = .ok Term.true := by
  cases a <;> simp [«member/2»]

theorem member_later_match (element firstElement tail : Term) :
    «member/2» element (.cons firstElement (.cons element tail)) = .ok Term.true := by
  simp only [«member/2»]
  split
  · rfl
  · simp

theorem keymember_later_match (firstElement tail : Term) :
    «keymember/3» (.atom "key") (.integer 1)
      (.cons firstElement (.cons (.tuple #[.atom "key"]) tail)) = .ok Term.true := by
  have found : ∃ fields,
      «keyfind/3» (.atom "key") (.integer 1)
        (.cons firstElement (.cons (.tuple #[.atom "key"]) tail)) = .ok (.tuple fields) := by
    cases firstElement <;> simp [«keyfind/3»]
    case tuple elements =>
      split
      · split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨fields, found⟩ := found
  simp [«keymember/3», found]

private def floatOne : Term.FiniteFloat :=
  ⟨false, 1023, 0⟩

/-- Membership uses exact equality, so an integer does not match an equal float. -/
theorem member_exact :
    «member/2» (.integer 1) (.cons (.float floatOne) .nil) = .ok Term.false := by
  simp [«member/2»]

theorem member_improper :
    «member/2» (.atom "c") (.cons (.atom "a") (.atom "b")) = .error (.error (.atom "badarg")) := by
  simp [«member/2»]

theorem member_non_list :
    «member/2» (.atom "a") (.atom "foo") = .error (.error (.atom "badarg")) := rfl

theorem keyfind_position_requires_a_positive_small_integer :
    «keyfind/3» (.atom "a") (.integer (2 ^ 59 - 1)) .nil = .ok Term.false ∧
    «keyfind/3» (.atom "a") (.integer (2 ^ 59)) .nil = .error (.error (.atom "badarg")) := by
  constructor <;> cbv

theorem keyfind_rounds_a_small_integer_key_when_the_tuple_field_is_float :
    let float : Term := .float ⟨false, 1076, 0⟩
    let integer : Term := .integer 9007199254740993
    «keyfind/3» integer (.integer 1) (.cons (.tuple #[float]) .nil) = .ok (.tuple #[float]) ∧
    «keyfind/3» float (.integer 1) (.cons (.tuple #[integer]) .nil) = .ok Term.false := by
  constructor <;> cbv

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.lists
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Lists

end LynxTest.Modules.Lists
