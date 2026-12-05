module

public import LynxTest.ShenSelfKillReader
meta import LynxTest.ProofAudit

namespace LynxTest.ShenCodecBytes

open Lynx.Shen.GeneratedShenSyntax LynxTest.ShenCodecDecoder
open LynxTest.ShenSelfKillReader (byteArgument)
open LynxTest.ShenSelfKillWrapper (lexWrapper)

private def procedure : Procedure :=
  ⟨"lj.bytes-string", [⟨[.list []], .token "\"\""⟩,
    ⟨[.prefix [.variable "Byte"] (.variable "More")],
      .call "cn" [.call "n->string" [.variable "Byte"],
        .call "lj.bytes-string" [.variable "More"]]⟩]⟩

private def text : String :=
  "(define lj.bytes-string\n  [] -> \"\"\n  [Byte | More] -> (cn (n->string Byte) (lj.bytes-string More)))\n\n"

private def precedingSource : String := include_str "../../Shen/tests/fixtures/codec_utf8_source.txt"

private def sourceMatches : Bool :=
  (sourcePrefix == precedingSource ++ "\n" ++ text) &&
    (source == sourcePrefix ++ decoderText) &&
    (lexWrapper text == lexWrapper (renderProcedure procedure))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem source_exact : sourceMatches = true := by decide +kernel

private def arg (xs : List UInt8) : SValue := .list (xs.map fun b => .integer b.toNat)

private theorem selects_nil : chooseDriverClause procedure.clauses [arg []] =
    some (.token "\"\"", []) := rfl

private theorem selects_cons (b : UInt8) (bs : List UInt8) :
    chooseDriverClause procedure.clauses [arg (b :: bs)] =
      some (.call "cn" [.call "n->string" [.variable "Byte"],
        .call "lj.bytes-string" [.variable "More"]],
        [("More", arg bs), ("Byte", .integer b.toNat)]) := rfl

/-- Intermediate native strings carry raw bytes, including incomplete UTF-8
sequences. Only the final result is interpreted as a Lean string. -/
public def runClause (rec : SValue → Option (List UInt8))
    (nstring : Int → Option (List UInt8))
    (cn : List UInt8 → List UInt8 → Option (List UInt8))
    (input : SValue) : Option (List UInt8) :=
  if sourceMatches then do
    let (body, env) ← chooseDriverClause procedure.clauses [input]
    match body with
    | .token "\"\"" => some []
    | .call "cn" [.call "n->string" [.variable "Byte"], .call "lj.bytes-string" [.variable "More"]] => do
        let .integer b ← lookup "Byte" env | none
        let more ← lookup "More" env
        let head ← nstring b
        let tail ← rec more
        cn head tail
    | _ => none
  else none

public theorem raw_conversion (rec : SValue → Option (List UInt8))
    (nstring : Int → Option (List UInt8))
    (cn : List UInt8 → List UInt8 → Option (List UInt8))
    (clause : ∀ input, rec input = runClause rec nstring cn input)
    (nativeN : ∀ b : UInt8, nstring b.toNat = some [b])
    (nativeCn : ∀ a b, cn a b = some (a ++ b))
    (bs : List UInt8) : rec (.list (bs.map fun b => .integer b.toNat)) = some bs := by
  change rec (arg bs) = _
  induction bs with
  | nil => rw [clause, runClause, source_exact, ite_eq_left rfl, selects_nil]; rfl
  | cons b bs ih =>
    rw [clause, runClause, source_exact, ite_eq_left rfl, selects_cons]
    change (do let head ← nstring b.toNat; let tail ← rec (arg bs); cn head tail) = _
    rw [nativeN, ih]
    exact nativeCn [b] bs

public theorem final_conversion (rec : SValue → Option (List UInt8))
    (nstring : Int → Option (List UInt8))
    (cn : List UInt8 → List UInt8 → Option (List UInt8))
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, rec input = runClause rec nstring cn input)
    (nativeN : ∀ b : UInt8, nstring b.toNat = some [b])
    (nativeCn : ∀ a b, cn a b = some (a ++ b))
    (bridge : ∀ input, external "lj.bytes-string" [input] =
      (rec input).map (fun raw => .string (String.fromUTF8Lossy ⟨raw.toArray⟩)))
    (bytes : ByteArray) : external "lj.bytes-string" [byteArgument bytes] =
      some (.string (String.fromUTF8Lossy bytes)) := by
  rw [bridge]
  change (rec (.list (bytes.data.toList.map fun b => .integer b.toNat))).map _ = _
  rw [raw_conversion rec nstring cn clause nativeN nativeCn]
  cases bytes
  simp

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.ShenCodecBytes

end LynxTest.ShenCodecBytes
