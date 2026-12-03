import LynxTest.Fixtures.ShenOtpSequenceWorker
import LynxTest.ProofAudit

namespace LynxTest.ShenOtpSequenceWorker

def encode (xs : List Int) : Lynx.Term :=
  xs.foldr (fun x tail => .cons (.integer x) tail) .nil

def series (n : Nat) (a d : Int) : List Int :=
  (List.range n).map (fun (i : Nat) => a + (i : Int) * d)

theorem seriesStep (n : Nat) (a d : Int) :
    series (n+1) a d = series n a d ++ [a + (n : Int) * d] := by
  simp [series, List.range_succ, List.map_append]

theorem worker (n : Nat) (a d : Int) (tail : List Int) :
    Erlang.lists.«seq_loop/4» (.integer n) (.integer (a + ((n : Int)-1)*d))
      (.integer d) (encode tail) = .ok (encode (series n a d ++ tail)) := by
  induction n using Nat.strongRecOn generalizing tail with
  | ind n ih =>
    rw [Erlang.lists.«seq_loop/4».eq_def]
    by_cases four : 4 ≤ n
    · have returned := ih (n-4) (by omega)
          ([a + ((n : Int)-4)*d, a + ((n : Int)-3)*d,
            a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] ++ tail)
      have nEq : n = (n-4)+1+1+1+1 := by omega
      have arith (k : Int) : a + k*d-d = a + (k-1)*d := by simp only [Int.sub_mul, Int.one_mul]; omega
      simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«-/2_integers»,
        show (4 : Int) ≤ n by omega, ite_true, Lynx.Except.ok_bind]
      simp only [arith]
      have expanded : series n a d = series (n-4) a d ++
          [a + ((n : Int)-4)*d, a + ((n : Int)-3)*d,
           a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] := by
        conv => lhs; rw [nEq]
        simp only [seriesStep, Int.natCast_add, Int.natCast_sub four,
          Int.cast_ofNat_Int, List.append_assoc, List.cons_append, List.nil_append]
        congr 10 <;> omega
      simpa [encode, expanded, Int.natCast_sub four, Int.sub_sub,
        List.append_assoc] using returned
    · by_cases two : 2 ≤ n
      · have returned := ih (n-2) (by omega)
            ([a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] ++ tail)
        have nEq : n = (n-2)+1+1 := by omega
        have arith (k : Int) : a + k*d-d = a + (k-1)*d := by simp only [Int.sub_mul, Int.one_mul]; omega
        simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«-/2_integers»,
          show ¬ (4 : Int) ≤ n by omega, show (2 : Int) ≤ n by omega,
          ite_true, ite_false, Lynx.Except.ok_bind]
        simp only [arith]
        have expanded : series n a d = series (n-2) a d ++
            [a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] := by
          conv => lhs; rw [nEq]
          simp only [seriesStep, Int.natCast_add, Int.natCast_sub two,
            Int.cast_ofNat_Int, List.append_assoc, List.cons_append, List.nil_append]
          congr 10 <;> omega
        simpa [encode, expanded, Int.natCast_sub two, Int.sub_sub,
          List.append_assoc] using returned
      · have small : n = 0 ∨ n = 1 := by omega
        rcases small with rfl | rfl <;>
          simp [Erlang.erlang.«>=/2_integers», series, encode]

theorem worker_length (n : Nat) (a d : Int) :
    ∃ xs : List Int, xs.length = n ∧
      Erlang.lists.«seq_loop/4» (.integer n) (.integer (a + ((n : Int)-1)*d))
        (.integer d) .nil = .ok (encode xs) := by
  refine ⟨series n a d, by simp [series], ?_⟩
  simpa [encode] using worker n a d []

theorem seq1_length_and_first (n : Nat) (positive : 1 ≤ n) :
    (series n 1 1).length = n ∧
    Erlang.lists.«seq_loop/4» (.integer n) (.integer n) (.integer 1) .nil =
      .ok (encode (series n 1 1)) ∧
    (series n 1 1).head? = some 1 := by
  constructor
  · simp [series]
  constructor
  · have h := worker n 1 1 []
    have last : (1 : Int) + ((n : Int) - 1) = n := by omega
    simpa [encode, last] using h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [series, List.range_succ_eq_map]
    simp

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``worker
  LynxTest.ProofAudit.checkDeclaration ``worker_length
  LynxTest.ProofAudit.checkDeclaration ``seq1_length_and_first

end LynxTest.ShenOtpSequenceWorker
