import Lynx.Modules.Erlang.lists
import Lynx.Modules.Erlang.erlang.Guards
import LynxTest.ProofAudit
import Std.Tactic

namespace LynxTest.ShenQueueReverse

open Lynx

private def encode (xs : List Term) : Term := xs.foldr Term.cons .nil

private theorem reverseEncode (xs : List Term) (tail : Term) :
    Erlang.lists.«reverse/2» (encode xs) tail =
      .ok (xs.reverse.foldr Term.cons tail) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    change Erlang.lists.«reverse/2» (encode xs) (.cons x tail) = _
    rw [ih, List.reverse_cons, List.foldr_append]
    rfl

private theorem lengthEncode (xs : List Term) :
    Erlang.erlang.«length/1» (encode xs) = .ok (.integer (Int.ofNat xs.length)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Erlang.erlang.«length/1» (.cons x (encode xs)) = _
    rw [Erlang.erlang.«length/1», ih]
    rfl

private theorem successfulList (xs tail result : Term)
    (h : Erlang.lists.«reverse/2» xs tail = .ok result) :
    ∃ items, encode items = xs := by
  cases xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs =>
    obtain ⟨items, rfl⟩ := successfulList xs (.cons x tail) result h
    exact ⟨x :: items, rfl⟩
  | _ => simp [Erlang.lists.«reverse/2»] at h
termination_by sizeOf xs

theorem reverseEmptyInvolution (xs reversed : Term)
    (h : Erlang.lists.«reverse/2» xs .nil = .ok reversed) :
    Erlang.lists.«reverse/2» reversed .nil = .ok xs := by
  obtain ⟨items, rfl⟩ := successfulList _ _ _ h
  rw [reverseEncode] at h
  cases h
  change Erlang.lists.«reverse/2» (encode items.reverse) .nil = .ok (encode items)
  rw [reverseEncode, List.reverse_reverse]
  rfl

theorem reverseEmptyLength (xs reversed : Term)
    (h : Erlang.lists.«reverse/2» xs .nil = .ok reversed) :
    Erlang.erlang.«length/1» reversed = Erlang.erlang.«length/1» xs := by
  obtain ⟨items, rfl⟩ := successfulList _ _ _ h
  rw [reverseEncode] at h
  cases h
  change Erlang.erlang.«length/1» (encode items.reverse) = _
  rw [lengthEncode, lengthEncode, List.length_reverse]

theorem frontInteriorIndices (index frontLength : Int)
    (positive : 1 ≤ index) (interior : index < frontLength) :
    let moved := index - 1
    let spare := frontLength - index
    0 ≤ moved ∧ 1 ≤ spare ∧ frontLength = moved + spare + 1 := by
  omega

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenQueueReverse

end LynxTest.ShenQueueReverse
