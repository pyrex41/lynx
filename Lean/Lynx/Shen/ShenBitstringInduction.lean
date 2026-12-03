module

public import Lynx.Term.Bitstring.Matching

namespace Lynx.Shen.ShenBitstringInduction

open Lynx.Term.Bitstring

/-- A positive byte-multiple element width. This is deliberately not a
certificate for arbitrary, possibly unaligned, bitstring inputs. -/
public def Aligned (bits : List Bool) : Prop := bits.length % 8 = 0

/-- The executable match fails on a short input. -/
public theorem short_match (bits : List Bool) (width : Nat)
    (short : bits.length < width) :
    matchInteger (ofBits bits) (.integer width) 1 false false = none := by
  simp [matchInteger, ofBits, pack_toBits, Nat.not_le_of_gt short]

/-- Full elements leave exactly the suffix, with a strictly smaller term.
This is the recursive premise a checker may use, not a trusted reduction. -/
public theorem full_match (head tail : List Bool) (positive : 0 < head.length) :
    matchInteger (ofBits (head ++ tail)) (.integer head.length) 1 false false =
        some (.integer (decodeInteger head false), ofBits tail) ∧
      sizeOf (ofBits tail) < sizeOf (ofBits (head ++ tail)) := by
  refine ⟨matchInteger_prefix head tail, ?_⟩
  simp only [ofBits_sizeOf, List.length_append]
  omega

/-- Exhaustive induction for byte-aligned input and a fixed positive,
byte-aligned element width. The residual case is nonempty and too short for
one element; it is not silently identified with the empty bitstring. -/
public theorem aligned_induct (width : Nat) (positive : 0 < width)
    (widthAligned : width % 8 = 0) (P : Lynx.Term → Prop)
    (nil : P (ofBits []))
    (full : ∀ head tail, head.length = width → Aligned tail →
      P (ofBits tail) → P (ofBits (head ++ tail)))
    (residual : ∀ bits, Aligned bits → 0 < bits.length →
      bits.length < width → P (ofBits bits)) :
    ∀ bits, Aligned bits → P (ofBits bits) := by
  intro bits
  induction hlen : bits.length using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    intro aligned
    by_cases empty : bits.length = 0
    · have : bits = [] := List.eq_nil_of_length_eq_zero empty
      simpa [this] using nil
    · by_cases enough : width ≤ bits.length
      · let head := bits.take width
        let tail := bits.drop width
        have headLength : head.length = width := by
          simp [head, List.length_take, Nat.min_eq_left enough]
        have tailLength : tail.length = bits.length - width := by simp [tail]
        have tailAligned : Aligned tail := by
          unfold Aligned at aligned ⊢
          rw [tailLength]
          omega
        have smaller : tail.length < n := by rw [tailLength, ← hlen]; omega
        have step := full head tail headLength tailAligned (ih tail.length smaller tail rfl tailAligned)
        simpa [head, tail] using step
      · exact residual bits aligned (by omega) (by omega)

end Lynx.Shen.ShenBitstringInduction
