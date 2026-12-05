module

public import LynxTest.ShenSelfKillDecoder
public import Lynx.Shen.GeneratedDriverEval
meta import LynxTest.ProofAudit

/-! Source-linked `lj.decode-json` clauses and structural wire correspondence.
The native reader, UTF-8 primitives, and native execution remain external. -/
@[expose] public section
namespace LynxTest.ShenCodecDecoder

open Lynx.Shen.GeneratedShenSyntax Lynx.Shen.ReplayTransport
open LynxTest.ShenSelfKillWrapper (lexWrapper lexWrapperChars)

def source : String := include_str "../../Shen/shen/codec.shen"

def decoder : Procedure :=
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call
  ⟨"lj.decode-json", [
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

/-- Reader correspondence for a structural wire. The `jb` marker is
reserved: only the byte wrapper introduces it at the head of a list. -/
inductive ReadsWire {Bytes : Type} (byteArgument : Bytes → SValue) :
    Wire Bytes → SValue → Prop where
  | symbol (name : String) : ReadsWire byteArgument (.symbol name) (.symbol name)
  | bytes (bytes : Bytes) :
      ReadsWire byteArgument (.bytes bytes) (.list [.symbol "jb", byteArgument bytes])
  | nil : ReadsWire byteArgument .nil (.list [])
  | cons {head tail : Wire Bytes} {value : SValue} {rest : List SValue}
      (headRead : ReadsWire byteArgument head value)
      (tailRead : ReadsWire byteArgument tail (.list rest))
      (notMarker : value ≠ .symbol "jb") :
      ReadsWire byteArgument (.cons head tail) (.list (value :: rest))

def runDecoderClause (external : String → List SValue → Option SValue) (input : SValue) :
    Option SValue :=
  if decoderSourceMatches then do
    let (body, bindings) ← chooseDriverClause decoder.clauses [input]
    evalDriver external 16 body bindings
  else none

private theorem selectCons (head : SValue) (tail : List SValue)
    (notMarker : head ≠ .symbol "jb") :
    chooseDriverClause decoder.clauses [.list (head :: tail)] =
      some (Syntax.prefix [Syntax.call "lj.decode-json" [Syntax.variable "Head"]]
        (Syntax.call "lj.decode-json" [Syntax.variable "Tail"]),
        [("Tail", .list tail), ("Head", head)]) := by
  have markerFails : matchDriver (.token "jb") head [] = none := by
    cases head with
    | symbol name =>
        have different : "jb" ≠ name := fun eq => notMarker (congrArg SValue.symbol eq.symm)
        simp [matchDriver, different]
    | integer | string | list => rfl
  have firstFails : matchDriver (.list [.token "jb", .variable "Bytes"])
      (.list (head :: tail)) [] = none := by
    change ((matchDriver (.token "jb") head []).bind fun next =>
      matchDriverList [.variable "Bytes"] tail next) = none
    rw [markerFails]
    rfl
  have secondMatches : matchDriver (.prefix [.variable "Head"] (.variable "Tail"))
      (.list (head :: tail)) [] = some [("Tail", .list tail), ("Head", head)] := by
    rfl
  simp only [decoder, chooseDriverClause, matchDriverArgs, firstFails, secondMatches]
  rfl

private theorem evalPrefix (external : String → List SValue → Option SValue)
    (fuel : Nat) (head tail : Syntax) (bindings : Bindings) :
    evalDriver external (fuel + 1) (.prefix [head] tail) bindings =
      (evalDriver external fuel head bindings).bind (fun value =>
        (evalDriver external fuel tail bindings).bind (fun
          | .list values => some (.list (value :: values))
          | _ => none)) := by
  rw [evalDriver.eq_def]
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def]
  cases evalDriver external fuel head bindings <;> rfl

private theorem decodeCons (external : String → List SValue → Option SValue)
    (head : SValue) (tail : List SValue) (notMarker : head ≠ .symbol "jb") :
    runDecoderClause external (.list (head :: tail)) =
      (external "lj.decode-json" [head]).bind (fun value =>
        (external "lj.decode-json" [.list tail]).bind (fun
          | .list values => some (.list (value :: values))
          | _ => none)) := by
  simp only [runDecoderClause, decoder_source_tokens, ↓reduceIte, selectCons head tail notMarker]
  change evalDriver external 16
    (.prefix [.call "lj.decode-json" [.variable "Head"]] (.call "lj.decode-json" [.variable "Tail"]))
    [("Tail", .list tail), ("Head", head)] = _
  have headEval : evalDriver external 15 (.call "lj.decode-json" [.variable "Head"])
      [("Tail", .list tail), ("Head", head)] = external "lj.decode-json" [head] := by
    rfl
  have tailEval : evalDriver external 15 (.call "lj.decode-json" [.variable "Tail"])
      [("Tail", .list tail), ("Head", head)] = external "lj.decode-json" [.list tail] := by
    rfl
  rw [show (16 : Nat) = 15 + 1 from rfl, evalPrefix, headEval, tailEval]

private theorem decodedList (value : Decoded) :
    (toSValue value).bind (fun
      | .list xs => some xs
      | _ => none) = toSValues value := by
  cases value with
  | symbol | text | nil => rfl
  | cons head tail =>
      simp only [toSValue, toSValues]
      cases toSValue head <;> cases toSValues tail <;> rfl

def wireByteLeaves {Bytes : Type} : Wire Bytes → List Bytes
  | .bytes bytes => [bytes]
  | .cons head tail => wireByteLeaves head ++ wireByteLeaves tail
  | _ => []

/-- Discharge recursive decoder correspondence by induction over the read
wire. Native execution is represented by a local clause contract, rather
than by assuming the whole decoded request already agrees with the model. -/
theorem decoded_wire_agrees_scoped {Bytes : Type}
    (byteArgument : Bytes → SValue) (unbytes : Bytes → String)
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    {wire : Wire Bytes} {input : SValue} (read : ReadsWire byteArgument wire input)
    (valid : ∀ bytes ∈ wireByteLeaves wire, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes ∈ wireByteLeaves wire,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (unbytes bytes))) :
    external "lj.decode-json" [input] = toSValue (decode unbytes wire) := by
  induction read with
  | symbol name =>
      simp only [clause, runDecoderClause, decoder_source_tokens, ↓reduceIte]
      rfl
  | bytes bytes =>
      simp only [clause, runDecoderClause, decoder_source_tokens, ↓reduceIte]
      exact decoder_valid_bytes external (byteArgument bytes) _
        (valid bytes (by simp [wireByteLeaves])) (convert bytes (by simp [wireByteLeaves]))
  | nil =>
      simp only [clause, runDecoderClause, decoder_source_tokens, ↓reduceIte]
      rfl
  | @cons head tail value rest _ _ notMarker headIH tailIH =>
      have hv := headIH (fun b h => valid b (by simp [wireByteLeaves, h]))
        (fun b h => convert b (by simp [wireByteLeaves, h]))
      have tv := tailIH (fun b h => valid b (by simp [wireByteLeaves, h]))
        (fun b h => convert b (by simp [wireByteLeaves, h]))
      rw [clause, decodeCons external value rest notMarker, hv, tv]
      simp only [decode, toSValue]
      rw [← decodedList (decode unbytes tail)]
      cases toSValue (decode unbytes head) <;>
        cases toSValue (decode unbytes tail) with
        | none => rfl
        | some result => cases result <;> rfl

theorem decoded_wire_agrees {Bytes : Type}
    (byteArgument : Bytes → SValue) (unbytes : Bytes → String)
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (unbytes bytes)))
    {wire : Wire Bytes} {input : SValue} (read : ReadsWire byteArgument wire input) :
    external "lj.decode-json" [input] = toSValue (decode unbytes wire) :=
  decoded_wire_agrees_scoped byteArgument unbytes external clause read
    (fun b _ => valid b) (fun b _ => convert b)

private theorem encodedHeadNotMarker {Bytes : Type}
    (bytes : String → Bytes) (byteArgument : Bytes → SValue)
    (value : Value) {out : SValue} (read : ReadsWire byteArgument (encode bytes value) out) :
    out ≠ .symbol "jb" := by
  cases value <;> simp only [encode] at read <;> cases read <;> simp

mutual
  theorem encoded_value_readable {Bytes : Type} (bytes : String → Bytes)
      (byteArgument : Bytes → SValue) (value : Value) :
      ∃ input, ReadsWire byteArgument (encode bytes value) input := by
    cases value with
    | null => exact ⟨_, .symbol "jnull"⟩
    | true => exact ⟨_, .symbol "jtrue"⟩
    | false => exact ⟨_, .symbol "jfalse"⟩
    | text text => exact ⟨_, .bytes (bytes text)⟩
    | integer text =>
        exact ⟨_, .cons (.symbol "ji") (.cons (.bytes (bytes text)) .nil (by simp)) (by simp)⟩
    | array items =>
        obtain ⟨_, read⟩ := encoded_items_readable bytes byteArgument items
        exact ⟨_, .cons (.symbol "ja") (.cons read .nil (by simp)) (by simp)⟩
    | object entries =>
        obtain ⟨_, read⟩ := encoded_entries_readable bytes byteArgument entries
        exact ⟨_, .cons (.symbol "jo") (.cons read .nil (by simp)) (by simp)⟩

  theorem encoded_items_readable {Bytes : Type} (bytes : String → Bytes)
      (byteArgument : Bytes → SValue) (items : Items) :
      ∃ values, ReadsWire byteArgument (encodeItems bytes items) (.list values) := by
    cases items with
    | nil => exact ⟨[], .nil⟩
    | cons head tail =>
        obtain ⟨_, headRead⟩ := encoded_value_readable bytes byteArgument head
        obtain ⟨_, tailRead⟩ := encoded_items_readable bytes byteArgument tail
        exact ⟨_, .cons headRead tailRead (encodedHeadNotMarker bytes byteArgument head headRead)⟩

  theorem encoded_entries_readable {Bytes : Type} (bytes : String → Bytes)
      (byteArgument : Bytes → SValue) (entries : Entries) :
      ∃ values, ReadsWire byteArgument (encodeEntries bytes entries) (.list values) := by
    cases entries with
    | nil => exact ⟨[], .nil⟩
    | cons key value tail =>
        obtain ⟨_, valueRead⟩ := encoded_value_readable bytes byteArgument value
        obtain ⟨_, tailRead⟩ := encoded_entries_readable bytes byteArgument tail
        exact ⟨_, .cons (.cons (.bytes (bytes key))
          (.cons valueRead .nil (encodedHeadNotMarker bytes byteArgument value valueRead))
          (by simp)) tailRead (by simp)⟩
end

/-- The local codec contracts supply the decoder premise used by the
source-wrapper acceptance theorem. -/
theorem native_decoder_agrees_of_read {Bytes : Type} (bytes : String → Bytes)
    (byteArgument : Bytes → SValue) (unbytes : Bytes → String)
    (wireArgument : Wire Bytes → SValue)
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (unbytes bytes)))
    (value : Value) (read : ReadsWire byteArgument (encode bytes value) (wireArgument (encode bytes value))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees bytes unbytes wireArgument external value := by
  intro out decoded
  exact (decoded_wire_agrees byteArgument unbytes external clause valid convert read).symm.trans decoded

end LynxTest.ShenCodecDecoder

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenCodecDecoder
