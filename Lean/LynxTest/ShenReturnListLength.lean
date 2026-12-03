import Lynx.Shen.ReturnListLength
import LynxTest.ShenOtpSequenceWorker
import LynxTest.ProofAudit

namespace LynxTest.ShenReturnListLength

open Lynx Lynx.Shen.ReturnListLength
open LynxTest.ShenOtpSequenceWorker

/- Proposed Shen rule syntax (design only; no shared kernel change):

  [returns-list Call Length First]

`First` is `[none]` or `[some Value]`, not an unconstrained head. A rule
introducing this judgment must establish one proper list witness XS together
with `[returns Call (encode XS)]`, `length XS = Length`, and
`head? XS = First`. It may not independently invent the three facts.
For elimination, a goal such as

  [implies [returns-list Call N [some H]]
           [exists Tail [and [returns Call [cons H Tail]]
                             [list-length Tail (- N 1)]]]]

requires lexical freshness for Tail and the arithmetic side condition implied
by N > 0. This is a proposed surface rule, not an implemented Shen parser or
proof rule. `seq1_cons` below is its kernel-checked semantic shape.
-/

private theorem encode_integers (xs : List Int) :
    Lynx.Shen.ReturnListLength.encode (xs.map Term.integer) = ShenOtpSequenceWorker.encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Lynx.Shen.ReturnListLength.encode, ShenOtpSequenceWorker.encode, ih]

/-- The witness is obtained from the theorem about the generated OTP worker;
no abstract list specification is substituted for the real call. -/
theorem seq1_known (n : Nat) (positive : 1 ≤ n) :
    Known (Erlang.lists.«seq_loop/4» (.integer n) (.integer n) (.integer 1) .nil)
      n (some (.integer 1)) := by
  obtain ⟨length, returned, first⟩ := seq1_length_and_first n positive
  refine ⟨(series n 1 1).map Term.integer, ?_, by simpa using length, ?_⟩
  · simpa [encode_integers] using returned
  · cases h : series n 1 1 with
    | nil => simp [h] at first
    | cons x xs =>
      simp [h] at first
      simp [first]

/-- The generated accumulator theorem also supplies a proper witness for any
integer tail, not just the empty accumulator used by `seq1_known`. -/
theorem worker_known (n : Nat) (a d : Int) (tail : List Int) :
    Known (Erlang.lists.«seq_loop/4» (.integer n)
      (.integer (a + ((n : Int) - 1) * d)) (.integer d)
      (ShenOtpSequenceWorker.encode tail))
      (n + tail.length) (((series n a d ++ tail).map Term.integer).head?) := by
  refine ⟨(series n a d ++ tail).map Term.integer, ?_, ?_, rfl⟩
  · rw [encode_integers]
    exact worker n a d tail
  · simp [series]

/-- The returned cons cell exposes the stated head and leaves exactly n-1
elements, even though the generated worker uses an accumulator. -/
theorem seq1_cons (n : Nat) (positive : 1 ≤ n) :
    ∃ tail : List Term,
      Erlang.lists.«seq_loop/4» (.integer n) (.integer n) (.integer 1) .nil =
        .ok (.cons (.integer 1) (Lynx.Shen.ReturnListLength.encode tail)) ∧
      n = tail.length + 1 :=
  cons (seq1_known n positive)

example (n : Nat) (positive : 1 ≤ n) :
    0 < n := (positive_iff_first (seq1_known n positive)).2 (by simp)

example (n m : Nat) (a b : Option Term)
    (h : Known (.ok (.cons (.integer 1) .nil) : Except String Term) n a)
    (k : Known (.ok (.cons (.integer 1) .nil) : Except String Term) m b) :
    n = m ∧ a = b := consistent h k

end LynxTest.ShenReturnListLength

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ReturnListLength
  LynxTest.ProofAudit.checkModule `LynxTest.ShenReturnListLength
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenReturnListLength.seq1_known
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenReturnListLength.seq1_cons
