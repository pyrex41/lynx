import LynxTest.ProofAudit
import LynxTest.ShenNativeBytePrimitives

/-! The optimized Shen/JIT 0.13 `h_cn_bytes` path (`src/runtime/jit.c`)
copies whole little-endian words, shifting `b` onto the trailing bytes of `a`.
The checked model is the copy itself: allocation, collection, and the slow
path that calls the C fallback stay outside it. -/

namespace LynxTest.ShenProductionSoundness

def padded (bs : List UInt8) : List UInt8 :=
  bs ++ List.replicate ((8 - bs.length % 8) % 8) 0

def payloadWords (bs : List UInt8) : Nat := (bs.length + 7) / 8

def takeWords (bs : List UInt8) (n : Nat) : List (List UInt8) :=
  (List.range n).map fun i => (bs.drop (8 * i)).take 8

def spill (r : Nat) (v : List UInt8) : List UInt8 :=
  v.drop (8 - r) ++ List.replicate (8 - r) 0

def splice (r : Nat) (w v : List UInt8) : List UInt8 :=
  w.take r ++ v.take (8 - r)

def mergeLoop (r : Nat) : List UInt8 → List (List UInt8) → List UInt8 × List UInt8
  | w, [] => ([], w)
  | w, v :: vs =>
    let copied := mergeLoop r (spill r v) vs
    (splice r w v ++ copied.1, copied.2)

def partialWord (a : List UInt8) : List UInt8 :=
  ((padded a).drop (8 * (a.length / 8))).take 8

def hCnBytes (a b : List UInt8) : List UInt8 :=
  let q := a.length / 8
  let r := a.length % 8
  let nb := payloadWords b
  let n := (a.length + b.length + 7) / 8
  let head := (takeWords (padded a) q).flatten
  let ys := takeWords (padded b) nb
  if n = 0 then
    List.replicate 8 0
  else if r = 0 then
    head ++ ys.flatten
  else
    let copied := mergeLoop r (partialWord a) ys
    if q + nb < n then head ++ copied.1 ++ copied.2 else head ++ copied.1

theorem take_drop_take (xs : List UInt8) (m k : Nat) :
    xs.take (m + k) = xs.take m ++ (xs.drop m).take k := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [Nat.succ_add]
      exact congrArg (fun t => x :: t) (ih xs)

theorem take_append_len (xs ys : List UInt8) (k : Nat) :
    (xs ++ ys).take (xs.length + k) = xs ++ ys.take k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_add, ih]

theorem takeWords_eq_take (bs : List UInt8) (n : Nat) :
    (takeWords bs n).flatten = bs.take (8 * n) := by
  induction n with
  | zero => simp [takeWords]
  | succ n ih =>
    rw [takeWords, List.range_succ]
    simp only [List.map_append, List.map_singleton, List.flatten_append]
    rw [← takeWords, ih]
    simp [Nat.mul_succ, ← take_drop_take]

theorem padded_length (b : List UInt8) : (padded b).length = 8 * payloadWords b := by
  have hmod : 8 * (b.length / 8) + b.length % 8 = b.length := Nat.div_add_mod b.length 8
  generalize hr : b.length % 8 = r at hmod
  have hlt : r < 8 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  by_cases hz : r = 0
  · subst hz
    simp [padded, hr, payloadWords] at hmod ⊢
    omega
  · have hpos : 0 < r := Nat.pos_of_ne_zero hz
    have hextra : (8 - r) % 8 = 8 - r := by omega
    simp [padded, hr, payloadWords, List.length_append, List.length_replicate, hextra] at hmod ⊢
    omega

theorem pad_split (b : List UInt8) :
    padded b = b ++ List.replicate (8 * payloadWords b - b.length) 0 := by
  have extra : (8 - b.length % 8) % 8 = 8 * payloadWords b - b.length := by
    have h := padded_length b
    simp [padded, List.length_append, List.length_replicate] at h
    omega
  simp [padded, extra]

theorem padded_take_prefix (bs : List UInt8) :
    (takeWords (padded bs) (bs.length / 8)).flatten = bs.take (8 * (bs.length / 8)) := by
  rw [takeWords_eq_take]
  exact List.take_append_of_le_length (Nat.mul_div_le bs.length 8)

theorem padded_words (b : List UInt8) :
    (takeWords (padded b) (payloadWords b)).flatten = padded b := by
  rw [takeWords_eq_take, ← padded_length]
  exact List.take_length

theorem drop_padded (a : List UInt8) :
    (padded a).drop (8 * (a.length / 8)) =
      a.drop (8 * (a.length / 8)) ++ List.replicate ((8 - a.length % 8) % 8) 0 := by
  rw [padded]
  exact List.drop_append_of_le_length (Nat.mul_div_le a.length 8)

theorem partial_prefix (a : List UInt8) :
    (partialWord a).take (a.length % 8) = a.drop (8 * (a.length / 8)) := by
  have hsuf : (a.drop (8 * (a.length / 8))).length = a.length % 8 := by
    have hmod : 8 * (a.length / 8) + a.length % 8 = a.length := Nat.div_add_mod a.length 8
    simp [List.length_drop]
    omega
  have hwhole : ((padded a).drop (8 * (a.length / 8))).length ≤ 8 := by
    rw [drop_padded, List.length_append, List.length_drop, List.length_replicate]
    have hmod : 8 * (a.length / 8) + a.length % 8 = a.length := Nat.div_add_mod a.length 8
    omega
  rw [partialWord, List.take_of_length_le hwhole, drop_padded,
    List.take_append_of_le_length (Nat.le_of_eq hsuf.symm)]
  rw [← hsuf]
  exact List.take_length

theorem word_mem_length (b : List UInt8) {v : List UInt8}
    (hv : v ∈ takeWords (padded b) (payloadWords b)) : v.length = 8 := by
  simp only [takeWords, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨i, hi, rfl⟩
  have hlen : (padded b).length = 8 * payloadWords b := padded_length b
  have hdrop : ((padded b).drop (8 * i)).length = (padded b).length - 8 * i :=
    List.length_drop
  have hge : 8 ≤ ((padded b).drop (8 * i)).length := by
    rw [hdrop, hlen]; omega
  rw [List.length_take, Nat.min_eq_left hge]

theorem spill_take (r : Nat) (_hr : r ≤ 8) (v : List UInt8) (hv : v.length = 8) :
    (spill r v).take r = v.drop (8 - r) := by
  have hdrop : (v.drop (8 - r)).length = r := by
    simp [List.length_drop, hv]; omega
  rw [spill, List.take_append_of_le_length (Nat.le_of_eq hdrop.symm)]
  have htake := List.take_length (l := v.drop (8 - r))
  rw [hdrop] at htake
  exact htake

theorem spill_length (r : Nat) (_hr : r ≤ 8) (v : List UInt8) (hv : v.length = 8) :
    (spill r v).length = 8 := by
  simp [spill, List.length_drop, List.length_replicate, hv]

theorem mergeLoop_spec (r : Nat) (hr : r ≤ 8) (w : List UInt8) (hw : w.length = 8)
    (ys : List (List UInt8)) (hys : ∀ v ∈ ys, v.length = 8) :
    (mergeLoop r w ys).1.length = 8 * ys.length ∧
    (mergeLoop r w ys).2.length = 8 ∧
    (mergeLoop r w ys).1 ++ ((mergeLoop r w ys).2).take r =
      w.take r ++ ys.flatten := by
  induction ys generalizing w with
  | nil => simp [mergeLoop, hw]
  | cons v vs ih =>
    have hv : v.length = 8 := hys v (List.Mem.head _)
    have hvs : ∀ u ∈ vs, u.length = 8 := fun u hu => hys u (List.Mem.tail _ hu)
    have hsp := spill_length r hr v hv
    obtain ⟨hrest, hw', heq⟩ := ih (spill r v) hsp hvs
    have hstep : mergeLoop r w (v :: vs) =
        (splice r w v ++ (mergeLoop r (spill r v) vs).1,
          (mergeLoop r (spill r v) vs).2) := by
      simp [mergeLoop]
    have hs : (splice r w v).length = 8 := by
      simp [splice, List.length_take, hw, hv]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      simp [hs, hrest]
      omega
    · rw [hstep]
      simpa using hw'
    · rw [hstep]
      rw [spill_take r hr v hv] at heq
      simp only [splice, List.append_assoc]
      rw [heq]
      simp [← List.append_assoc, List.take_append_drop, List.flatten_cons]

theorem partial_length (a : List UInt8) (hr0 : a.length % 8 ≠ 0) :
    (partialWord a).length = 8 := by
  have hmod : 8 * (a.length / 8) + a.length % 8 = a.length := Nat.div_add_mod a.length 8
  have hlt : a.length % 8 < 8 := Nat.mod_lt _ (by decide)
  have hpos : 0 < a.length % 8 := Nat.pos_of_ne_zero hr0
  have hextra : (8 - a.length % 8) % 8 = 8 - a.length % 8 := by omega
  have hlen : (padded a).length = 8 * (a.length / 8 + 1) := by
    simp [padded, List.length_append, List.length_replicate, hextra]
    omega
  have hdrop : ((padded a).drop (8 * (a.length / 8))).length = 8 := by
    simp [List.length_drop, hlen]
    omega
  simp [partialWord, List.length_take, hdrop]




theorem empty_take : (hCnBytes [] []).take 0 = [] := by
  simp [hCnBytes]

theorem aligned_shape (a b : List UInt8)
    (hn : (a.length + b.length + 7) / 8 ≠ 0) (hr : a.length % 8 = 0) :
    hCnBytes a b =
      (takeWords (padded a) (a.length / 8)).flatten ++
        (takeWords (padded b) (payloadWords b)).flatten := by
  simp [hCnBytes, hn, hr]

theorem unaligned_shape (a b : List UInt8)
    (hn : (a.length + b.length + 7) / 8 ≠ 0) (hr : a.length % 8 ≠ 0) :
    hCnBytes a b =
      let q := a.length / 8
      let copied := mergeLoop (a.length % 8) (partialWord a) (takeWords (padded b) (payloadWords b))
      let head := (takeWords (padded a) q).flatten
      if q + payloadWords b < (a.length + b.length + 7) / 8 then
        head ++ copied.1 ++ copied.2
      else head ++ copied.1 := by
  simp [hCnBytes, hn, hr]

theorem take_join_prefix (out spill : List UInt8) (r k : Nat)
    (hr : r ≤ spill.length) (hk : k ≤ out.length + r) :
    (out ++ spill).take k = (out ++ spill.take r).take k := by
  have hlen : k ≤ (out ++ spill.take r).length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hr]
    exact hk
  have hsum : out ++ spill = (out ++ spill.take r) ++ spill.drop r := by
    rw [List.append_assoc, List.take_append_drop]
  rw [hsum, List.take_append_of_le_length hlen]


theorem hCnBytes_take (a b : List UInt8) :
    (hCnBytes a b).take (a.length + b.length) = a ++ b := by
  by_cases hn : (a.length + b.length + 7) / 8 = 0
  · have : a.length + b.length + 7 < 8 := by omega
    have ha : a.length = 0 := by omega
    have hb : b.length = 0 := by omega
    cases a with
    | cons _ _ => simp at ha
    | nil =>
      cases b with
      | cons _ _ => simp at hb
      | nil => simp
  · have hn' : (a.length + b.length + 7) / 8 ≠ 0 := hn
    by_cases hr0 : a.length % 8 = 0
    · have hmod : 8 * (a.length / 8) + a.length % 8 = a.length := Nat.div_add_mod a.length 8
      have hhead : (takeWords (padded a) (a.length / 8)).flatten = a := by
        rw [padded_take_prefix]
        rw [hr0] at hmod
        exact List.take_of_length_le (by omega)
      rw [aligned_shape a b hn' hr0, hhead, padded_words, pad_split]
      have hidx : a.length + b.length = a.length + b.length := rfl
      rw [take_append_len, List.take_append_of_le_length (by simp), List.take_length]
    · let q := a.length / 8
      let r := a.length % 8
      let nb := payloadWords b
      let ys := takeWords (padded b) nb
      have hwords : ∀ v ∈ ys, v.length = 8 := fun _ hv => word_mem_length b hv
      have hwlen := partial_length a hr0
      have hr : r < 8 := Nat.mod_lt _ (by decide)
      obtain ⟨hout, hspill, heq⟩ := mergeLoop_spec r (Nat.le_of_lt hr) (partialWord a) hwlen ys hwords
      have hjoined :
          (mergeLoop r (partialWord a) ys).1 ++ ((mergeLoop r (partialWord a) ys).2).take r =
            (a.drop (8 * q) ++ b) ++ List.replicate (8 * nb - b.length) 0 := by
        rw [heq, partial_prefix, padded_words, pad_split, List.append_assoc]
      have hhead : (takeWords (padded a) q).flatten = a.take (8 * q) := padded_take_prefix a
      rw [unaligned_shape a b hn' hr0]
      by_cases hstore : q + nb < (a.length + b.length + 7) / 8
      · rw [ite_eq_left hstore, hhead]
        have htakeLen : (a.take (8 * q)).length = 8 * q := by
          rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le a.length 8)]
        have hidx : a.length + b.length = (a.take (8 * q)).length + (r + b.length) := by
          have hmod : a.length = 8 * q + r := (Nat.div_add_mod a.length 8).symm
          omega
        rw [hidx, List.append_assoc, take_append_len]
        have hspillLe : r ≤ ((mergeLoop r (partialWord a) ys).2).length := by
          rw [hspill]; exact Nat.le_of_lt hr
        have hys : ys.length = nb := by
          unfold ys takeWords
          rw [List.length_map, List.length_range]
        have hfit : b.length ≤ 8 * nb := by
          have h := padded_length b
          simp [padded, List.length_append, List.length_replicate] at h
          omega
        have hk : r + b.length ≤ (mergeLoop r (partialWord a) ys).1.length + r := by
          have := hout
          omega
        have hdropLen : (a.drop (8 * q)).length = r := by
          have hmod : a.length = 8 * q + r := (Nat.div_add_mod a.length 8).symm
          simp [List.length_drop, hmod]
        rw [take_join_prefix _ _ r (r + b.length) hspillLe hk, hjoined, List.append_assoc, ← hdropLen,
          take_append_len, List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          ← List.append_assoc, List.take_append_drop]
      · rw [ite_eq_right hstore, hhead]
        have htakeLen : (a.take (8 * q)).length = 8 * q := by
          rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le a.length 8)]
        have hidx : a.length + b.length = (a.take (8 * q)).length + (r + b.length) := by
          have hmod : a.length = 8 * q + r := (Nat.div_add_mod a.length 8).symm
          omega
        rw [hidx, take_append_len]
        have hys : ys.length = nb := by
          unfold ys takeWords
          rw [List.length_map, List.length_range]
        have hden : (a.length + b.length + 7) / 8 = (8 * q + r + b.length + 7) / 8 := by
          have hmod : 8 * q + r = a.length := Nat.div_add_mod a.length 8
          omega
        have hle : r + b.length ≤ 8 * nb := by
          have hiff : q + nb < (8 * q + r + b.length + 7) / 8 ↔ r + b.length > 8 * nb := by omega
          omega
        have houtLen : (mergeLoop r (partialWord a) ys).1.length = 8 * nb := by
          have := hout
          omega
        have hspillLe : r ≤ ((mergeLoop r (partialWord a) ys).2).length := by
          rw [hspill]; exact Nat.le_of_lt hr
        have hdropLen : (a.drop (8 * q)).length = r := by
          have hmod : a.length = 8 * q + r := (Nat.div_add_mod a.length 8).symm
          simp [List.length_drop, hmod]
        have hlenLe : r + b.length ≤ (mergeLoop r (partialWord a) ys).1.length := by
          rw [houtLen]; exact hle
        have hcut :
            ((mergeLoop r (partialWord a) ys).1).take (r + b.length) =
              ((mergeLoop r (partialWord a) ys).1 ++ (mergeLoop r (partialWord a) ys).2).take
                (r + b.length) :=
          (List.take_append_of_le_length hlenLe).symm
        have hjoinLe : r + b.length ≤ (mergeLoop r (partialWord a) ys).1.length + r := by omega
        rw [hcut, take_join_prefix _ _ r (r + b.length) hspillLe hjoinLe, hjoined, List.append_assoc,
          ← hdropLen, take_append_len,
          List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          ← List.append_assoc, List.take_append_drop]


/-- Significant bytes of the word copy. One zero word is stored for the empty
string, matching the minimum object payload, and is not part of the value. -/
def jitCn (a b : List UInt8) : Option (List UInt8) :=
  some ((hCnBytes a b).take (a.length + b.length))

theorem jitCn_append (a b : List UInt8) : jitCn a b = some (a ++ b) := by
  simp [jitCn, hCnBytes_take]

/-- The JIT word copy and the checked C `memcpy` fallback agree. -/
theorem jit_word_copy_matches_fallback (a b : List UInt8) :
    (hCnBytes a b).take (a.length + b.length) =
      LynxTest.ShenNativeBytePrimitives.concatInto a b
        (List.replicate (a.length + b.length) 0) := by
  rw [hCnBytes_take]
  exact (LynxTest.ShenNativeBytePrimitives.concat_into a b _
    (by simp)).symm

/-- `lj.bytes-string` preserves its raw bytes when `cn` is the JIT word copy
and `n->string` is the checked one-byte cache. -/
theorem jit_word_copy_preserves_bytes
    (rec : Lynx.Shen.GeneratedShenSyntax.SValue → Option (List UInt8))
    (warm : Option (List (List UInt8)))
    (initialized : warm = none ∨ warm = some LynxTest.ShenNativeBytePrimitives.cache)
    (clause : ∀ input, rec input = LynxTest.ShenCodecBytes.runClause rec
      (LynxTest.ShenNativeBytePrimitives.nstring warm) jitCn input)
    (bytes : List UInt8) :
    rec (.list (bytes.map fun b => .integer b.toNat)) = some bytes :=
  LynxTest.ShenCodecBytes.raw_conversion rec
    (LynxTest.ShenNativeBytePrimitives.nstring warm) jitCn clause
    (LynxTest.ShenNativeBytePrimitives.nativeN warm initialized) jitCn_append bytes

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.ShenProductionSoundness

end LynxTest.ShenProductionSoundness
