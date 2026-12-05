import Lynx.Shen.ShenBitstringInduction
import Lynx.Modules.Erlang.erlang.Guards
import LynxTest.ProofAudit

open Lynx.Term.Bitstring Lynx.Shen.ShenBitstringInduction

theorem append_aligned_suffix (acc suffix : List Bool) (ha : Aligned acc) (hs : Aligned suffix) :
    append (ofBits acc) (ofBits suffix) = .ok (ofBits (acc ++ suffix)) ∧
    Aligned (acc ++ suffix) ∧
    Erlang.erlang.«byte_size/1» (ofBits (acc ++ suffix)) =
      .ok (.integer (acc.length / 8 + suffix.length / 8 : Nat)) := by
  refine ⟨append_bits acc suffix, ?_, ?_⟩
  · unfold Aligned at *
    simp only [List.length_append]
    omega
  · simp [Erlang.erlang.«byte_size/1», ofBits, pack_size]
    unfold Aligned at *
    omega

theorem append_two_blocks (acc a b : List Bool) :
    (append (ofBits acc) (ofBits a) >>= fun next => append next (ofBits b)) =
      append (ofBits acc) (ofBits (a ++ b)) := by
  simp only [append_bits, Bind.bind, Except.bind, List.append_assoc]

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``append_aligned_suffix
  LynxTest.ProofAudit.checkDeclaration ``append_two_blocks

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ShenBitstringInduction
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.short_match
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.full_match
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ShenBitstringInduction.aligned_induct
