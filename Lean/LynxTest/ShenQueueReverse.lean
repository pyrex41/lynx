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

private theorem appendEncode (xs ys : List Term) :
    Erlang.erlang.«++/2» (encode xs) (encode ys) = .ok (encode (xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Erlang.erlang.«++/2» (.cons x (encode xs)) (encode ys) = _
    rw [Erlang.erlang.«++/2», ih]
    rfl

theorem reverseAppendOrder (left right whole revPrefix revSuffix revWhole : Term)
    (pre : Erlang.lists.«reverse/2» left .nil = .ok revPrefix)
    (suf : Erlang.lists.«reverse/2» right .nil = .ok revSuffix)
    (all : Erlang.lists.«reverse/2» whole .nil = .ok revWhole)
    (joined : Erlang.erlang.«++/2» left right = .ok whole) :
    Erlang.erlang.«++/2» revSuffix revPrefix = .ok revWhole := by
  obtain ⟨p, rfl⟩ := successfulList _ _ _ pre
  obtain ⟨s, rfl⟩ := successfulList _ _ _ suf
  rw [appendEncode] at joined
  cases joined
  rw [reverseEncode] at pre suf all
  cases pre
  cases suf
  cases all
  change Erlang.erlang.«++/2» (encode s.reverse) (encode p.reverse) =
    .ok (encode (p ++ s).reverse)
  rw [appendEncode, List.reverse_append]

theorem reverseAppendWithTail (left right whole tail moved revRight revWhole : Term)
    (pre : Erlang.lists.«reverse/2» left tail = .ok moved)
    (suf : Erlang.lists.«reverse/2» right .nil = .ok revRight)
    (all : Erlang.lists.«reverse/2» whole tail = .ok revWhole)
    (joined : Erlang.erlang.«++/2» left right = .ok whole) :
    Erlang.erlang.«++/2» revRight moved = .ok revWhole := by
  obtain ⟨p, rfl⟩ := successfulList _ _ _ pre
  obtain ⟨s, rfl⟩ := successfulList _ _ _ suf
  rw [appendEncode] at joined
  cases joined
  rw [reverseEncode] at pre suf all
  cases pre
  cases suf
  cases all
  rw [List.reverse_append, List.foldr_append]
  generalize p.reverse.foldr Term.cons tail = rest
  induction s.reverse with
  | nil => rfl
  | cons x xs ih =>
    change Erlang.erlang.«++/2» (encode xs) rest = _ at ih
    change Erlang.erlang.«++/2» (.cons x (encode xs)) rest = _
    rw [Erlang.erlang.«++/2», ih]
    rfl

theorem reverseWithTail (xs reversed head result : Term)
    (reversal : Erlang.lists.«reverse/2» xs .nil = .ok reversed)
    (withTail : Erlang.lists.«reverse/2» xs (.cons head .nil) = .ok result) :
    Erlang.erlang.«++/2» reversed (.cons head .nil) = .ok result := by
  obtain ⟨items, rfl⟩ := successfulList _ _ _ reversal
  rw [reverseEncode] at reversal withTail
  cases reversal
  cases withTail
  change Erlang.erlang.«++/2» (encode items.reverse) (encode [head]) =
    .ok (items.reverse.foldr Term.cons (.cons head .nil))
  rw [appendEncode, encode, List.foldr_append]
  rfl

theorem frontInteriorIndices (index frontLength : Int)
    (positive : 1 ≤ index) (interior : index < frontLength) :
    let moved := index - 1
    let spare := frontLength - index
    0 ≤ moved ∧ 1 ≤ spare ∧ frontLength = moved + spare + 1 := by
  omega

theorem rearInteriorIndices (index frontLength rearLength : Int)
    (afterFront : frontLength < index) (beforeEnd : index < frontLength + rearLength) :
    let moved := rearLength - (index - frontLength) - 1
    let remaining := index - frontLength
    0 ≤ moved ∧ 1 ≤ remaining ∧ rearLength = moved + remaining + 1 ∧
      remaining + frontLength = index := by
  omega

theorem boundaryHalfIndices (length : Int) (nonempty : 3 ≤ length) :
    let middle := length.tdiv 2
    let remaining := length - middle
    1 ≤ middle ∧ 1 ≤ remaining ∧ length = middle + remaining := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ length)]
  omega

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenQueueReverse

end LynxTest.ShenQueueReverse
