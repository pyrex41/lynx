import Std
import LynxTest.ProofAudit
import LynxTest.ShenCodecBytes

/-! Algorithm-level model of the pinned Shen/JIT byte cache and C
concatenation fallback (runtime/prims.c). Allocation, object layout, GC,
and the optimized JIT concatenation path are outside this model. -/
namespace LynxTest.ShenNativeBytePrimitives

abbrev Bytes := List UInt8

def copy (src dst : Bytes) : Bytes :=
  match src, dst with
  | s :: ss, _ :: ds => s :: copy ss ds
  | [], ds => ds
  | _ :: _, [] => []

def copyAt (offset : Nat) (src dst : Bytes) : Bytes :=
  dst.take offset ++ copy src (dst.drop offset)

theorem copy_prefix (src pad tail : Bytes) (h : pad.length = src.length) :
    copy src (pad ++ tail) = src ++ tail := by
  induction src generalizing pad with
  | nil => cases pad <;> simp_all [copy]
  | cons s ss ih =>
    cases pad with
    | nil => simp at h
    | cons p ps =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [copy, ih ps h]

def concatInto (a b dst : Bytes) : Bytes :=
  copyAt a.length b (copyAt 0 a dst)

theorem concat_into (a b dst : Bytes) (h : dst.length = a.length + b.length) :
    concatInto a b dst = a ++ b := by
  have hp : (dst.take a.length).length = a.length := by simp [List.length_take, h]
  have ht : (dst.drop a.length).length = b.length := by simp [h]
  have hfirst : copy a dst = a ++ dst.drop a.length := by
    conv => lhs; rw [← List.take_append_drop a.length dst]
    exact copy_prefix a (dst.take a.length) (dst.drop a.length) hp
  simp only [concatInto, copyAt, List.take_zero, List.drop_zero, List.nil_append, hfirst]
  rw [List.take_left, List.drop_left]
  have hsecond := copy_prefix b (dst.drop a.length) [] ht
  simpa using congrArg (a ++ ·) hsecond

def cache : List Bytes := (List.range 256).map fun i => [UInt8.ofNat i]

def fillCache (i : Nat) (slots : List Bytes) : List Bytes :=
  match slots with
  | [] => []
  | _ :: remaining => [UInt8.ofNat i] :: fillCache (i + 1) remaining

theorem fillCache_range (i : Nat) (slots : List Bytes) :
    fillCache i slots = (List.range' i slots.length).map (fun n => [UInt8.ofNat n]) := by
  induction slots generalizing i with
  | nil => simp [fillCache]
  | cons _ rest ih => simp [fillCache, List.range'_succ, ih]

theorem fillCache_complete (slots : List Bytes) (h : slots.length = 256) :
    fillCache 0 slots = cache := by
  rw [fillCache_range, h]
  simp [cache, List.range_eq_range']

theorem cache_entry (b : UInt8) : cache[b.toNat]? = some [b] := by
  have h : b.toNat < 256 := b.toNat_lt
  simp [cache, h]

def nstring (warm : Option (List Bytes)) (n : Int) : Option Bytes :=
  if 0 ≤ n ∧ n ≤ 255 then (warm.getD cache)[n.toNat]? else none

theorem nativeN (warm : Option (List Bytes))
    (h : warm = none ∨ warm = some cache) (b : UInt8) :
    nstring warm b.toNat = some [b] := by
  have hb := b.toNat_lt
  have hguard : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 255 := by omega
  rcases h with rfl | rfl <;>
    simpa [nstring, hguard] using cache_entry b

def cn (a b : Bytes) : Option Bytes :=
  some (concatInto a b (List.replicate (a.length + b.length) 0))

theorem nativeCn (a b : Bytes) : cn a b = some (a ++ b) := by
  simp [cn, concat_into]

theorem fallbackCodec (rec : Lynx.Shen.GeneratedShenSyntax.SValue → Option Bytes)
    (warm : Option (List Bytes)) (initialized : warm = none ∨ warm = some cache)
    (clause : ∀ input, rec input = LynxTest.ShenCodecBytes.runClause rec (nstring warm) cn input)
    (bytes : Bytes) :
    rec (.list (bytes.map fun b => .integer b.toNat)) = some bytes :=
  LynxTest.ShenCodecBytes.raw_conversion rec (nstring warm) cn clause
    (nativeN warm initialized) nativeCn bytes

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``fillCache_complete
  LynxTest.ProofAudit.checkDeclaration ``nativeN
  LynxTest.ProofAudit.checkDeclaration ``nativeCn
  LynxTest.ProofAudit.checkDeclaration ``fallbackCodec

end LynxTest.ShenNativeBytePrimitives
