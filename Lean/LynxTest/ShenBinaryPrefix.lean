import Lynx.Shen.ShenBitstringInduction
import LynxTest.ProofAudit

namespace LynxTest.ShenBinaryPrefix

open Lynx.Term.Bitstring
open Lynx.Shen.ShenBitstringInduction

/-- Specialize the existing aligned induction to Base64's 24-bit input
quantum, keeping both padded residual cases explicit. -/
theorem base64_induct (P : Lynx.Term → Prop)
    (empty : P (ofBits []))
    (one : ∀ bits, bits.length = 8 → P (ofBits bits))
    (two : ∀ bits, bits.length = 16 → P (ofBits bits))
    (full : ∀ head tail, head.length = 24 → Aligned tail →
      P (ofBits tail) → P (ofBits (head ++ tail))) :
    ∀ bits, Aligned bits → P (ofBits bits) := by
  apply aligned_induct 24 (by decide) (by decide) P empty full
  intro bits aligned positive short
  have lengths : bits.length = 8 ∨ bits.length = 16 := by
    unfold Aligned at aligned
    omega
  rcases lengths with eight | sixteen
  · exact one bits eight
  · exact two bits sixteen

/-- A full quantum can be read as three bytes, with an arbitrary suffix. -/
theorem three_bytes (bits : List Bool) (enough : 24 ≤ bits.length) :
    let a := bits.take 8
    let b := (bits.drop 8).take 8
    let c := (bits.drop 16).take 8
    let tail := bits.drop 24
    a.length = 8 ∧ b.length = 8 ∧ c.length = 8 ∧
      bits = a ++ b ++ c ++ tail := by
  dsimp
  have h8 : 8 ≤ bits.length := by omega
  refine ⟨by simp [Nat.min_eq_left h8],
    by simp [Nat.min_eq_left (show 8 ≤ bits.length - 8 by omega)],
    by simp [Nat.min_eq_left (show 8 ≤ bits.length - 16 by omega)], ?_⟩
  have hfirst := List.take_append_drop 8 bits
  have hsecond := List.take_append_drop 8 (bits.drop 8)
  have hthird := List.take_append_drop 8 (bits.drop 16)
  simp only [List.drop_drop] at hsecond hthird
  simp only [show 8 + 8 = 16 by decide, show 16 + 8 = 24 by decide] at hsecond hthird
  rw [← hthird] at hsecond
  rw [← hsecond] at hfirst
  simpa [List.append_assoc] using hfirst.symm

/-- The same exact bits split into four sextets, not three byte-valued
symbols. This is the representation consumed by the encoder recurrence. -/
theorem four_sextets (bits : List Bool) (enough : 24 ≤ bits.length) :
    let a := bits.take 6
    let b := (bits.drop 6).take 6
    let c := (bits.drop 12).take 6
    let d := (bits.drop 18).take 6
    let tail := bits.drop 24
    a.length = 6 ∧ b.length = 6 ∧ c.length = 6 ∧ d.length = 6 ∧
      bits = a ++ b ++ c ++ d ++ tail := by
  dsimp
  refine ⟨by simp [Nat.min_eq_left (show 6 ≤ bits.length by omega)],
    by simp [Nat.min_eq_left (show 6 ≤ bits.length - 6 by omega)],
    by simp [Nat.min_eq_left (show 6 ≤ bits.length - 12 by omega)],
    by simp [Nat.min_eq_left (show 6 ≤ bits.length - 18 by omega)], ?_⟩
  have h1 := List.take_append_drop 6 bits
  have h2 := List.take_append_drop 6 (bits.drop 6)
  have h3 := List.take_append_drop 6 (bits.drop 12)
  have h4 := List.take_append_drop 6 (bits.drop 18)
  simp only [List.drop_drop] at h2 h3 h4
  simp only [show 6 + 6 = 12 by decide, show 12 + 6 = 18 by decide,
    show 18 + 6 = 24 by decide] at h2 h3 h4
  rw [← h4] at h3
  rw [← h3] at h2
  rw [← h2] at h1
  simpa [List.append_assoc] using h1.symm

/-- The 48-bit fast path consists of two consecutive 24-bit quanta.
Each is itself exactly four sextets; the suffix is not constrained. This is
a structural fact, not an assertion that the guarded 24-bit encoder equation
can be applied to the first quantum while a second quantum remains. -/
theorem paired_quanta (bits : List Bool) (enough : 48 ≤ bits.length) :
    ∃ first second tail : List Bool,
      first.length = 24 ∧ second.length = 24 ∧
      bits = first ++ second ++ tail ∧
      (∃ a b c d : List Bool, a.length = 6 ∧ b.length = 6 ∧
        c.length = 6 ∧ d.length = 6 ∧ first = a ++ b ++ c ++ d) ∧
      (∃ a b c d : List Bool, a.length = 6 ∧ b.length = 6 ∧
        c.length = 6 ∧ d.length = 6 ∧ second = a ++ b ++ c ++ d) := by
  let first := bits.take 24
  let rest := bits.drop 24
  let second := rest.take 24
  let tail := rest.drop 24
  have firstLen : first.length = 24 := by
    simp [first, Nat.min_eq_left (show 24 ≤ bits.length by omega)]
  have restLen : rest.length ≥ 24 := by simp [rest]; omega
  have secondLen : second.length = 24 := by
    simp [second, Nat.min_eq_left restLen]
  have split : bits = first ++ second ++ tail := by
    have h := List.take_append_drop 24 bits
    have hrest := List.take_append_drop 24 rest
    change first ++ rest = bits at h
    change second ++ tail = rest at hrest
    rw [← hrest] at h
    simpa [List.append_assoc] using h.symm
  have fields (chunk : List Bool) (length : chunk.length = 24) :
      ∃ a b c d : List Bool, a.length = 6 ∧ b.length = 6 ∧
        c.length = 6 ∧ d.length = 6 ∧ chunk = a ++ b ++ c ++ d := by
    have h := four_sextets chunk (by omega)
    dsimp at h
    refine ⟨chunk.take 6, (chunk.drop 6).take 6, (chunk.drop 12).take 6,
      (chunk.drop 18).take 6, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have drop : chunk.drop 24 = [] := List.drop_eq_nil_of_le (by omega)
    simpa [drop] using h.2.2.2.2
  exact ⟨first, second, tail, firstLen, secondLen, split,
    fields first firstLen, fields second secondLen⟩

/-- The one-byte residual consists of a full sextet and two data bits.
The second sextet is formed by appending four zero bits, which the decoder
removes; the two following `=` characters are handled by the worker. -/
theorem residual_eight (bits : List Bool) (length : bits.length = 8) :
    ∃ a b : List Bool, a.length = 6 ∧ b.length = 2 ∧ bits = a ++ b ∧
      (b ++ List.replicate 4 false).length = 6 ∧
      (b ++ List.replicate 4 false).take 2 = b := by
  refine ⟨bits.take 6, bits.drop 6, ?_, ?_, (List.take_append_drop 6 bits).symm, ?_, ?_⟩
  · simp [List.length_take, length]
  · simp [List.length_drop, length]
  · simp [List.length_drop, length]
  · rw [List.take_append_of_le_length]
    · exact List.take_of_length_le (by simp [List.length_drop, length])
    · simp [List.length_drop, length]

/-- The two-byte residual ends with four data bits; its third sextet gets
two zero bits, which the decoder removes before the final `=`. -/
theorem residual_sixteen (bits : List Bool) (length : bits.length = 16) :
    ∃ a b c : List Bool, a.length = 6 ∧ b.length = 6 ∧ c.length = 4 ∧
      bits = a ++ b ++ c ∧ (c ++ List.replicate 2 false).length = 6 ∧
      (c ++ List.replicate 2 false).take 4 = c := by
  let a := bits.take 6
  let rest := bits.drop 6
  let b := rest.take 6
  let c := rest.drop 6
  have ha : a.length = 6 := by simp [a, List.length_take, length]
  have hb : b.length = 6 := by simp [b, rest, List.length_take, length]
  have hc : c.length = 4 := by simp [c, rest, length]
  have split : bits = a ++ b ++ c := by
    have h := List.take_append_drop 6 bits
    have hr := List.take_append_drop 6 rest
    change a ++ rest = bits at h
    change b ++ c = rest at hr
    rw [← hr] at h
    simpa [List.append_assoc] using h.symm
  refine ⟨a, b, c, ha, hb, hc, split, by simp [hc], ?_⟩
  rw [List.take_append_of_le_length]
  · exact List.take_of_length_le (by omega)
  · omega

/-
Evidence and checker hook:

`examples/otp/base64.exs` proves equations by unfolding the translated OTP
workers, not by assuming a generic 24-bit rewrite. `encode48` consumes eight
sextets when at least 48 bits remain; `encode24` consumes four sextets only
when its tail is aligned and shorter than 24 bits. `decode32` consumes four
encoded bytes and appends the original four sextets. The residual cases
`encode8`/`decode8` use widths 6+2 with two '=' bytes; `encode16`/`decode16`
use 6+6+4 with one '=' byte. The `byLength` proof composes those exact
equations with a universally quantified accumulator and an arbitrary tail.

An integration rule must instantiate `aligned_induct` on the exact binary
subject, retain all 0/8/16 residual obligations, expose the matching and
reassembly witnesses, and replay the actual 48-bit and guarded 24-bit worker
equations (including accumulator and padding), rather than trusting a
syntactic rewrite or assuming unconditional 24-bit encoder recursion.
These comments identify the existing proof; they are not a proof that Shen
already recognizes or replays these equations.
-/

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``base64_induct
  LynxTest.ProofAudit.checkDeclaration ``three_bytes
  LynxTest.ProofAudit.checkDeclaration ``four_sextets
  LynxTest.ProofAudit.checkDeclaration ``paired_quanta
  LynxTest.ProofAudit.checkDeclaration ``residual_eight
  LynxTest.ProofAudit.checkDeclaration ``residual_sixteen

end LynxTest.ShenBinaryPrefix
