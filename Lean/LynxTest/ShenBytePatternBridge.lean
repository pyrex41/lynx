import Lynx.Shen.ShenBitstringInduction
import LynxTest.ProofAudit

namespace LynxTest.ShenBytePatternBridge

open Lynx.Term.Bitstring
open Lynx.Shen.ShenBitstringInduction

/-- A symbolic fixed-width extraction witness, including the exact suffix
length needed to justify recursive calls. -/
theorem prefix_witness (bits : List Bool) (width : Nat)
    (enough : width ≤ bits.length) :
    ∃ n : Nat, ∃ rest : List Bool, n < 2 ^ width ∧
      bits = integerBits n width false ++ rest ∧
      rest.length = bits.length - width := by
  have reconstructed :
      integerBits (decodeInteger (bits.take width) false) width false = bits.take width := by
    simpa only [List.length_take_of_le enough] using integerBits_decodeInteger (bits.take width)
  refine ⟨decodeInteger (bits.take width) false, bits.drop width, ?_, ?_, by simp⟩
  · simpa only [List.length_take_of_le enough] using decodeInteger_lt (bits.take width)
  · rw [reconstructed, List.take_append_drop]

/-- The first byte of the Base64 decoder's generated pattern, including its
unit-one trailing bitstring capture. The suffix need not be byte-aligned. -/
theorem base64_first (n : Nat) (tail : List Bool) (bound : n < 256) :
    matchInteger (ofBits (integerBits n 8 false ++ tail)) (.integer 8) 1 false false =
        some (.integer n, ofBits tail) ∧
      matchTail (ofBits tail) (.atom "all") 1 = true ∧
      sizeOf (ofBits tail) < sizeOf (ofBits (integerBits n 8 false ++ tail)) := by
  have matched := full_match (integerBits n 8 false) tail (by simp [integerBits_length])
  refine ⟨?_, matchTail_bits tail, matched.2⟩
  simpa [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt bound] using matched.1

/-- The exact two operations emitted for an unsigned byte followed by
`rest/binary`: the suffix is accepted, aligned, and strictly smaller. -/
theorem byte_prefix (head tail : List Bool) (width : head.length = 8)
    (aligned : Aligned tail) :
    matchInteger (ofBits (head ++ tail)) (.integer 8) 1 false false =
        some (.integer (decodeInteger head false), ofBits tail) ∧
      matchTail (ofBits tail) (.atom "all") 8 = true ∧
      Aligned tail ∧ sizeOf (ofBits tail) < sizeOf (ofBits (head ++ tail)) := by
  have matched := full_match head tail (by omega)
  refine ⟨?_, ?_, aligned, matched.2⟩
  · simpa [width] using matched.1
  · simpa [matchTail, ofBits, pack_bitSize, Aligned] using aligned

/-- The byte pattern is exhaustive on aligned input: unlike a wider pattern,
there is no nonempty, aligned short residual case. -/
theorem byte_induct (P : Lynx.Term → Prop)
    (empty : P (ofBits []))
    (step : ∀ head tail, head.length = 8 → Aligned tail →
      matchInteger (ofBits (head ++ tail)) (.integer 8) 1 false false =
        some (.integer (decodeInteger head false), ofBits tail) →
      matchTail (ofBits tail) (.atom "all") 8 = true →
      sizeOf (ofBits tail) < sizeOf (ofBits (head ++ tail)) →
      P (ofBits tail) → P (ofBits (head ++ tail))) :
    ∀ bits, Aligned bits → P (ofBits bits) := by
  apply aligned_induct 8 (by decide) (by decide) P empty
  · intro head tail width aligned ih
    obtain ⟨matched, tailMatch, _, smaller⟩ := byte_prefix head tail width aligned
    exact step head tail width aligned matched tailMatch smaller ih
  · intro bits aligned nonempty short
    unfold Aligned at aligned
    omega

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``prefix_witness
  LynxTest.ProofAudit.checkDeclaration ``base64_first
  LynxTest.ProofAudit.checkDeclaration ``byte_prefix
  LynxTest.ProofAudit.checkDeclaration ``byte_induct

end LynxTest.ShenBytePatternBridge
