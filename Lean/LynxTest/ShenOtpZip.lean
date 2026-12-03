module

public import LynxTest.Fixtures.ShenOtpZip
meta import LynxTest.ProofAudit

@[expose] public section

namespace Elixir.ListsProofsTest.laws

theorem «unzip_zip/2» (xs : Lynx.Term) (ys : Lynx.Term)
    (requires : «unzip_zip:requires/2» xs ys = Except.ok Lynx.Term.true) :
    «unzip_zip:ensures/2» xs ys = Except.ok Lynx.Term.true := by
  let pair (p : Lynx.Term × Lynx.Term) : Lynx.Term := .tuple #[p.1, p.2]
  have reverse2 (l tail : List Lynx.Term) :
      Erlang.lists.«reverse/2» (Lynx.Term.list l) (Lynx.Term.list tail) =
        .ok (Lynx.Term.list (l.reverse ++ tail)) := by
    induction l generalizing tail with
    | nil => simp [Erlang.lists.«reverse/2»]
    | cons x xs ih =>
      simp only [Erlang.lists.«reverse/2»]
      rw [show Lynx.Term.cons x (Lynx.Term.list tail) = Lynx.Term.list (x :: tail) from rfl, ih]
      simp
  have reverse1 (l : List Lynx.Term) :
      Erlang.lists.«reverse/1» (Lynx.Term.list l) = .ok (Lynx.Term.list l.reverse) := by
    match l with
    | [] => simp [Erlang.lists.«reverse/1»]
    | [a] => simp [Erlang.lists.«reverse/1»]
    | [a, b] => simp [Erlang.lists.«reverse/1»]
    | a :: b :: c :: rest =>
      unfold Erlang.lists.«reverse/1»
      have reversed := reverse2 (c :: rest) [b, a]
      simp only at reversed ⊢
      rw [reversed]
      simp
  have unzipModel (ps : List (Lynx.Term × Lynx.Term)) (xs ys : List Lynx.Term) :
      Erlang.lists.«unzip/3» (Lynx.Term.list (ps.map pair)) (Lynx.Term.list xs) (Lynx.Term.list ys) =
        .ok (.tuple #[Lynx.Term.list (xs.reverse ++ ps.map Prod.fst),
          Lynx.Term.list (ys.reverse ++ ps.map Prod.snd)]) := by
    induction ps generalizing xs ys with
    | nil => simp [Erlang.lists.«unzip/3», reverse1]
    | cons p ps ih =>
      have returned := ih (p.1 :: xs) (p.2 :: ys)
      simpa [Erlang.lists.«unzip/3», pair] using returned
  have zipModel (xs ys : List Lynx.Term) (same : xs.length = ys.length) :
      Erlang.lists.«zip/2» (Lynx.Term.list xs) (Lynx.Term.list ys) =
        .ok (Lynx.Term.list ((xs.zip ys).map pair)) := by
    unfold Erlang.lists.«zip/2»
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [Erlang.lists.«zip/3»]
    | cons x xs ih =>
      cases ys with
      | nil => simp at same
      | cons y ys => simp_all [Erlang.lists.«zip/3», pair]
  have properModel (term : Lynx.Term)
      (valid : «proper_list/1» term = .ok Lynx.Term.true) :
      ∃ l, term = Lynx.Term.list l := by
    induction term with
    | nil => exact ⟨[], rfl⟩
    | cons head tail _ ih =>
      obtain ⟨l, rfl⟩ := ih (by simpa [«proper_list/1»] using valid)
      exact ⟨head :: l, rfl⟩
    | _ => simp [«proper_list/1»] at valid
  have lengthModel (l : List Lynx.Term) :
      Erlang.erlang.«length/1» (Lynx.Term.list l) = .ok (.integer l.length) := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [Erlang.erlang.«length/1», ih, Int.natCast_add]
  simp only [«unzip_zip:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨validXs, validYs⟩, sameLength⟩ := requires
  obtain ⟨xs, rfl⟩ := properModel xs validXs
  obtain ⟨ys, rfl⟩ := properModel ys validYs
  replace sameLength : xs.length = ys.length := by
    simp [lengthModel, Erlang.erlang.«=:=/2»] at sameLength
    omega
  have zipped := zipModel xs ys sameLength
  have unzipped := unzipModel (xs.zip ys) [] []
  simp only [List.reverse_nil, List.nil_append, List.map_fst_zip (Nat.le_of_eq sameLength),
    List.map_snd_zip (Nat.le_of_eq sameLength.symm)] at unzipped
  simp [«unzip_zip:ensures/2», Erlang.lists.«unzip/1», zipped, unzipped, Erlang.erlang.«=:=/2»]

end Elixir.ListsProofsTest.laws

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``Elixir.ListsProofsTest.laws.«unzip_zip/2»
