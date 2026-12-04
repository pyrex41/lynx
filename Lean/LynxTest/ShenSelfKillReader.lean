module

public import LynxTest.ShenCodecDecoder
meta import LynxTest.ProofAudit

/-! The concrete reader value expected for the normalized self-kill snapshot.
Native construction of this value is a separate correspondence obligation. -/
@[expose] public section
namespace LynxTest.ShenSelfKillReader

open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.ReplayTransport
open LynxTest.ShenCodecDecoder

def byteArgument (bytes : ByteArray) : SValue :=
  .list (bytes.data.toList.map fun byte => .integer byte.toNat)

mutual
  def wireValue : Wire ByteArray → SValue
    | .symbol name => .symbol name
    | .bytes bytes => .list [.symbol "jb", byteArgument bytes]
    | .nil => .list []
    | .cons head tail => .list (wireValue head :: wireElements tail)

  def wireElements : Wire ByteArray → List SValue
    | .cons head tail => wireValue head :: wireElements tail
    | .bytes bytes => [.symbol "jb", byteArgument bytes]
    | _ => []
end

private theorem readValue {wire : Wire ByteArray} {value : SValue}
    (read : ReadsWire byteArgument wire value) : wireValue wire = value := by
  induction read with
  | symbol | bytes | nil => rfl
  | @cons head tail value rest _ _ _ headIH tailIH =>
    have elements : wireElements tail = rest := by
      cases tail <;> simp_all [wireValue, wireElements]
    simp [wireValue, headIH, elements]

def snapshotWire : Wire ByteArray :=
  encode String.toByteArray LynxTest.ShenSelfKillSingle.snapshot

theorem snapshot_reads_wire :
    ReadsWire byteArgument snapshotWire (wireValue snapshotWire) := by
  obtain ⟨_, read⟩ := encoded_value_readable String.toByteArray byteArgument
    LynxTest.ShenSelfKillSingle.snapshot
  unfold snapshotWire
  rw [readValue read]
  exact read

/-- Checking the reader result against the concrete modeled value is
sufficient to discharge the structural reader premise of the codec. -/
theorem snapshot_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (readerAgreement : wireArgument snapshotWire = wireValue snapshotWire)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  apply native_decoder_agrees_of_read _ byteArgument _ _ _ clause valid convert
  change ReadsWire byteArgument snapshotWire (wireArgument snapshotWire)
  rw [readerAgreement]
  exact snapshot_reads_wire

end LynxTest.ShenSelfKillReader

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReader
