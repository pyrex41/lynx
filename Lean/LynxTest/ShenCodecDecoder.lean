module

public import LynxTest.ShenSelfKillDecoder
public import Lynx.Shen.GeneratedDriverEval
meta import LynxTest.ProofAudit

/-! Source-linked `lj.decode-json` byte-string clause. This models the
ordered clauses and valid-byte-string branch only. The UTF-8 recognizer,
byte-to-string conversion, and native Shen execution remain external. -/
@[expose] public section
namespace LynxTest.ShenCodecDecoder

open Lynx.Shen.GeneratedShenSyntax
open LynxTest.ShenSelfKillWrapper (lexWrapper lexWrapperChars)

def source : String := include_str "../../Shen/shen/codec.shen"

def decoder : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call
  return ⟨"lj.decode-json", [
    ⟨[l [t "jb", v "Bytes"]],
      c "if" [c "lj.utf8?" [v "Bytes"], c "lj.bytes-string" [v "Bytes"],
        c "simple-error" [t "\"invalid UTF-8 byte string in JSON transport\""]]⟩,
    ⟨[p [v "Head"] (v "Tail")],
      p [c "lj.decode-json" [v "Head"]] (c "lj.decode-json" [v "Tail"])⟩,
    ⟨[l []], l []⟩,
    ⟨[v "Other"], v "Other"⟩]⟩

def sourcePrefix : String := include_str "../../Shen/tests/fixtures/codec_prefix.txt"
def decoderText : String := include_str "../../Shen/tests/fixtures/codec_decode_source.txt"

/-- The fixture split is checked against the actual codec file. The lexer
keeps quote characters, but is not a general Shen reader. -/
def decoderSourceMatches : Bool :=
  (source == sourcePrefix ++ decoderText) &&
    (lexWrapper decoderText != none) &&
    (lexWrapper decoderText == lexWrapper (renderProcedure decoder))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem decoder_source_tokens : decoderSourceMatches = true := by decide +kernel

/-- The source-selected byte branch under the model's ordered matcher. -/
theorem decoder_selects_bytes (bytes : SValue) :
    chooseDriverClause decoder.clauses [.list [.symbol "jb", bytes]] =
      some (Syntax.call "if" [
        Syntax.call "lj.utf8?" [Syntax.variable "Bytes"],
        Syntax.call "lj.bytes-string" [Syntax.variable "Bytes"],
        Syntax.call "simple-error" [Syntax.token "\"invalid UTF-8 byte string in JSON transport\""]],
        [("Bytes", bytes)]) := by
  simp [decoder, chooseDriverClause, matchDriverArgs, matchDriver,
    matchDriverList, bindDriver, lookup]

/-- A `ja`-headed proper list is not the preceding `jb` clause, so the
recursive list clause is selected before the catch-all. -/
theorem decoder_selects_array_list (tail : List SValue) :
    chooseDriverClause decoder.clauses [.list (.symbol "ja" :: tail)] =
      some (Syntax.prefix
        [Syntax.call "lj.decode-json" [Syntax.variable "Head"]]
        (Syntax.call "lj.decode-json" [Syntax.variable "Tail"]),
        [("Tail", .list tail), ("Head", .symbol "ja")]) := by
  cases tail with
  | nil =>
      simp [decoder, chooseDriverClause, matchDriverArgs, matchDriver,
        matchDriverList, matchDriverPrefix, bindDriver, lookup]
  | cons head rest =>
      simp [decoder, chooseDriverClause, matchDriverArgs, matchDriver,
        matchDriverList, matchDriverPrefix, bindDriver, lookup]

private theorem call_utf8 (external : String → List SValue → Option SValue)
    (fuel : Nat) (args : List SValue) :
    callDriver external (fuel + 1) "lj.utf8?" args = external "lj.utf8?" args := by rfl

private theorem call_bytes (external : String → List SValue → Option SValue)
    (fuel : Nat) (args : List SValue) :
    callDriver external (fuel + 1) "lj.bytes-string" args =
      external "lj.bytes-string" args := by rfl

private theorem call_decode (external : String → List SValue → Option SValue)
    (fuel : Nat) (args : List SValue) :
    callDriver external (fuel + 1) "lj.decode-json" args =
      external "lj.decode-json" args := by rfl

set_option maxHeartbeats 2000000 in
/-- Under explicit native primitive callbacks, the selected branch returns
the byte-string conversion when validation returns true. -/
theorem decoder_valid_bytes (external : String → List SValue → Option SValue)
    (bytes result : SValue)
    (valid : external "lj.utf8?" [bytes] = some (.symbol "true"))
    (conversion : external "lj.bytes-string" [bytes] = some result) :
    (do
      let (body, bindings) ← chooseDriverClause decoder.clauses [.list [.symbol "jb", bytes]]
      evalDriver external 16 body bindings) = some result := by
  rw [decoder_selects_bytes]
  simp [evalDriver, call_utf8, call_bytes, lookup, valid, conversion]

set_option maxHeartbeats 2000000 in
/-- The list clause constructs the decoded head followed by the decoded
proper-list tail, assuming the two recursive calls return these values. -/
theorem decoder_array_list_step (external : String → List SValue → Option SValue)
    (tail decodedTail : List SValue) (decodedHead : SValue)
    (headCall : external "lj.decode-json" [.symbol "ja"] = some decodedHead)
    (tailCall : external "lj.decode-json" [.list tail] = some (.list decodedTail)) :
    (do
      let (body, bindings) ← chooseDriverClause decoder.clauses [.list (.symbol "ja" :: tail)]
      evalDriver external 16 body bindings) = some (.list (decodedHead :: decodedTail)) := by
  rw [decoder_selects_array_list]
  simp [evalDriver, call_decode, lookup, headCall, tailCall]

def runByteSource (external : String → List SValue → Option SValue) (bytes : SValue) :
    Option SValue :=
  if decoderSourceMatches then do
    let (body, bindings) ← chooseDriverClause decoder.clauses [.list [.symbol "jb", bytes]]
    evalDriver external 16 body bindings
  else none

/-- This is the byte-leaf decoder correspondence needed by the broader wire
relation. `byteArgument` and both native callbacks are still hypotheses. -/
theorem source_byte_leaf_agrees {Bytes : Type}
    (unbytes : Bytes → String) (byteArgument : Bytes → SValue)
    (external : String → List SValue → Option SValue) (bytes : Bytes)
    (valid : external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (conversion : external "lj.bytes-string" [byteArgument bytes] =
      some (.string (unbytes bytes))) :
    runByteSource external (byteArgument bytes) =
      Lynx.Shen.ReplayTransport.toSValue
        (Lynx.Shen.ReplayTransport.decode unbytes (.bytes bytes)) := by
  rw [runByteSource, decoder_source_tokens]
  simpa [Lynx.Shen.ReplayTransport.decode, Lynx.Shen.ReplayTransport.toSValue] using
    decoder_valid_bytes external (byteArgument bytes) (.string (unbytes bytes)) valid conversion

end LynxTest.ShenCodecDecoder

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenCodecDecoder
