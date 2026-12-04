module

public import LynxTest.ShenSelfKillWrapper
meta import LynxTest.ProofAudit

/-! Decoder-boundary audit. The native reader and native UTF-8 primitives
remain outside this model. -/
@[expose] public section
namespace LynxTest.ShenSelfKillDecoder

open Lynx.Shen.ReplayTransport Lynx.Shen.GeneratedShenSyntax

mutual
  theorem source_value_injective (x y : Decoded) (v : SValue)
      (hx : toSValue x = some v) (hy : toSValue y = some v) : x = y := by
    cases x <;> cases y <;>
      simp_all [toSValue, Option.bind_eq_some_iff]
    all_goals try obtain ⟨a, ha, b, hb, rfl⟩ := hx
    all_goals try obtain ⟨a, ha, b, hb, rfl⟩ := hy
    all_goals simp_all
    all_goals exact ⟨source_value_injective _ _ _ ha hy.1,
      source_values_injective _ _ _ hb hy.2⟩

  theorem source_values_injective (x y : Decoded) (v : List SValue)
      (hx : toSValues x = some v) (hy : toSValues y = some v) : x = y := by
    cases x <;> cases y <;>
      simp_all [toSValues, Option.bind_eq_some_iff]
    all_goals try obtain ⟨a, ha, b, hb, rfl⟩ := hx
    all_goals try obtain ⟨a, ha, b, hb, rfl⟩ := hy
    all_goals simp_all
    all_goals exact ⟨source_value_injective _ _ _ ha hy.1,
      source_values_injective _ _ _ hb hy.2⟩
end

/-- The only decoder correspondence needed at either wrapper argument:
when native decoding returns `out`, it agrees with the structural transport
decoder translated into the wrapper's proper-list `SValue` model. This is a
relation to be established for the real native reader, not an axiom. -/
def NativeDecoderAgrees {Bytes : Type}
    (bytes : String → Bytes) (unbytes : Bytes → String)
    (wireArgument : Wire Bytes → SValue)
    (external : String → List SValue → Option SValue) (value : Value) : Prop :=
  ∀ out, external "lj.decode-json" [wireArgument (encode bytes value)] = some out →
    toSValue (decode unbytes (encode bytes value)) = some out

/-- Source-wrapper acceptance forces equality of the complete normalized
modeled request and the captured snapshot, hence of their encoded wires.
The two per-value native decoder relations, snapshot argument, scalar byte
round-trip, and comparator soundness are explicit hypotheses. -/
theorem wrapper_acceptance_implies_normalized_wire_eq {Bytes : Type}
    (bytes : String → Bytes) (unbytes : Bytes → String)
    (roundtrip : ∀ s, unbytes (bytes s) = s)
    (wireArgument : Wire Bytes → SValue)
    (external : String → List SValue → Option SValue)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (input : Value) (decodedInput decodedSnapshot : SValue)
    (decodeInput : external "lj.decode-json" [wireArgument (encode bytes input)] = some decodedInput)
    (getSnapshot : external "scx.single-snapshot" [.integer 0] =
      some (wireArgument (encode bytes LynxTest.ShenSelfKillSingle.snapshot)))
    (decodeSnapshot :
      external "lj.decode-json"
        [wireArgument (encode bytes LynxTest.ShenSelfKillSingle.snapshot)] = some decodedSnapshot)
    (inputDecoder : NativeDecoderAgrees bytes unbytes wireArgument external input)
    (snapshotDecoder :
      NativeDecoderAgrees bytes unbytes wireArgument external LynxTest.ShenSelfKillSingle.snapshot)
    (compare : external "scx.source-compare" [.list [decodedInput, decodedSnapshot]] =
      LynxTest.ShenSelfKillSourceCompare.evaluateSource equal (.list [decodedInput, decodedSnapshot]))
    (accepted : LynxTest.ShenSelfKillWrapper.runWrapper external
      [wireArgument (encode bytes input), .string "ensures",
        LynxTest.ShenSelfKillWrapper.expectedCertificate] =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    input = LynxTest.ShenSelfKillSingle.snapshot ∧
      encode bytes input = encode bytes LynxTest.ShenSelfKillSingle.snapshot := by
  have compared := LynxTest.ShenSelfKillWrapper.wrapper_accepts_only_equal_and_all_runs
    external equal sound (wireArgument (encode bytes input)) decodedInput
    (wireArgument (encode bytes LynxTest.ShenSelfKillSingle.snapshot)) decodedSnapshot
    decodeInput getSnapshot decodeSnapshot compare accepted
  have decoded : decode unbytes (encode bytes input) =
      decode unbytes (encode bytes LynxTest.ShenSelfKillSingle.snapshot) := by
    apply source_value_injective _ _ decodedInput (inputDecoder _ decodeInput)
    rw [compared.1]
    exact snapshotDecoder _ decodeSnapshot
  rw [decode_encode bytes unbytes roundtrip, decode_encode bytes unbytes roundtrip] at decoded
  have same := expected_injective input LynxTest.ShenSelfKillSingle.snapshot decoded
  exact ⟨same, congrArg (encode bytes) same⟩

/-- Lean's UTF-8 encoder/decoder discharges the scalar round-trip premise.
It remains to relate the native byte reader to these Lean operations. -/
theorem wrapper_acceptance_implies_utf8_wire_eq
    (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (input : Value) (decodedInput decodedSnapshot : SValue)
    (decodeInput : external "lj.decode-json"
      [wireArgument (encode String.toByteArray input)] = some decodedInput)
    (getSnapshot : external "scx.single-snapshot" [.integer 0] =
      some (wireArgument (encode String.toByteArray LynxTest.ShenSelfKillSingle.snapshot)))
    (decodeSnapshot : external "lj.decode-json"
      [wireArgument (encode String.toByteArray LynxTest.ShenSelfKillSingle.snapshot)] =
        some decodedSnapshot)
    (inputDecoder : NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external input)
    (snapshotDecoder : NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot)
    (compare : external "scx.source-compare" [.list [decodedInput, decodedSnapshot]] =
      LynxTest.ShenSelfKillSourceCompare.evaluateSource equal (.list [decodedInput, decodedSnapshot]))
    (accepted : LynxTest.ShenSelfKillWrapper.runWrapper external
      [wireArgument (encode String.toByteArray input), .string "ensures",
        LynxTest.ShenSelfKillWrapper.expectedCertificate] =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    input = LynxTest.ShenSelfKillSingle.snapshot ∧
      encode String.toByteArray input =
        encode String.toByteArray LynxTest.ShenSelfKillSingle.snapshot :=
  wrapper_acceptance_implies_normalized_wire_eq String.toByteArray String.fromUTF8Lossy
    utf8_roundtrip wireArgument external equal sound input decodedInput decodedSnapshot
    decodeInput getSnapshot decodeSnapshot inputDecoder snapshotDecoder compare accepted

end LynxTest.ShenSelfKillDecoder

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillDecoder
