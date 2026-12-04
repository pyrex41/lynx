module

public import LynxTest.ShenCodecDecoder
meta import LynxTest.ProofAudit

/-! Reader semantics for the list-only transport fragment and its embedded
snapshot. Correspondence with the native implementation is separate. -/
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

/-- The inert fragment of the Shen reader's S-expression grammar. Parentheses
produce list data; brackets produce calls to `cons` in the loaded source. -/
inductive ReaderForm where
  | symbol (name : String)
  | quoted (text : String)
  | decimal (number : Int)
  | parens (children : List ReaderForm)
  | brackets (children : List ReaderForm)

mutual
  def readerForm (brackets : Bool) : SValue → ReaderForm
    | .symbol name => .symbol name
    | .integer number => .decimal number
    | .string text => .quoted text
    | .list items =>
      if brackets then .brackets (readerForms brackets items)
      else .parens (readerForms brackets items)

  def readerForms (brackets : Bool) : List SValue → List ReaderForm
    | [] => []
    | head :: tail => readerForm brackets head :: readerForms brackets tail
end

mutual
  /-- Unprocessed reading preserves parentheses and lowers bracket lists
  to nested calls to `cons`. -/
  def readForm : ReaderForm → SValue
    | .symbol name => .symbol name
    | .quoted text => .string text
    | .decimal number => .integer number
    | .parens children => .list (readForms children)
    | .brackets children =>
      (readForms children).foldr (fun head tail => .list [.symbol "cons", head, tail]) (.list [])

  def readForms : List ReaderForm → List SValue
    | [] => []
    | head :: tail => readForm head :: readForms tail
end

mutual
  private theorem readParens (value : SValue) : readForm (readerForm false value) = value := by
    cases value with
    | list items => exact congrArg SValue.list (readParensItems items)
    | symbol | integer | string => rfl

  private theorem readParensItems (items : List SValue) :
      readForms (readerForms false items) = items := by
    cases items with
    | nil => rfl
    | cons head tail =>
      simp only [readerForms, readForms, readParens head, readParensItems tail]
end

/-- Evaluate only the constructor expressions emitted for a bracket
snapshot. No other call is admitted. -/
inductive EvaluatesSnapshot : SValue → SValue → Prop where
  | symbol (name : String) : EvaluatesSnapshot (.symbol name) (.symbol name)
  | integer (value : Int) : EvaluatesSnapshot (.integer value) (.integer value)
  | string (text : String) : EvaluatesSnapshot (.string text) (.string text)
  | nil : EvaluatesSnapshot (.list []) (.list [])
  | cons {head tail value : SValue} {rest : List SValue}
      (headEval : EvaluatesSnapshot head value) (tailEval : EvaluatesSnapshot tail (.list rest)) :
      EvaluatesSnapshot (.list [.symbol "cons", head, tail]) (.list (value :: rest))

mutual
  private theorem readBrackets (value : SValue) :
      EvaluatesSnapshot (readForm (readerForm true value)) value := by
    cases value with
    | symbol => exact .symbol _
    | integer => exact .integer _
    | string => exact .string _
    | list items => exact readBracketsItems items

  private theorem readBracketsItems (items : List SValue) :
      EvaluatesSnapshot
        ((readForms (readerForms true items)).foldr
          (fun head tail => .list [.symbol "cons", head, tail]) (.list []))
        (.list items) := by
    cases items with
    | nil => exact .nil
    | cons head tail => exact .cons (readBrackets head) (readBracketsItems tail)
end

def requestForm : ReaderForm := readerForm false (wireValue snapshotWire)
def snapshotForm : ReaderForm := readerForm true (wireValue snapshotWire)

theorem request_form_reads : readForm requestForm = wireValue snapshotWire :=
  readParens _

theorem snapshot_form_evaluates :
    EvaluatesSnapshot (readForm snapshotForm) (readForm requestForm) := by
  rw [request_form_reads]
  exact readBrackets _

theorem snapshot_evaluation_unique {form left right : SValue}
    (first : EvaluatesSnapshot form left) (second : EvaluatesSnapshot form right) :
    left = right := by
  induction first generalizing right with
  | symbol | integer | string | nil => cases second; rfl
  | cons _ _ headIH tailIH =>
    cases second with
    | cons headEval tailEval =>
      cases headIH headEval
      cases tailIH tailEval
      rfl

def pinnedActions : String := include_str "../../Shen/tests/fixtures/pinned_reader_list_actions.txt"

def expectedActions : String :=
  "(shen.comb W2691 (cons (shen.cons-form W2685) W2690))\n" ++
  "(shen.comb W2702 (shen.add-sexpr W2696 W2701))\n" ++
  "((= () V2788) ())\n" ++
  "((cons? V2788) (cons cons (cons (hd V2788) (cons (shen.cons-form (tl V2788)) ()))))\n" ++
  "(true (cons V2769 V2770))\n"

set_option maxRecDepth 4096 in
/-- The captured semantic actions from the pinned generated reader. The
executable source audit checks their locations in the full generated file. -/
theorem pinned_actions_match : pinnedActions = expectedActions := by decide +kernel

/-- The empty and ordinary cons clauses of `shen.cons-form`. The `bar!`
branches cannot be used for a proper transport list. -/
def pinnedConsForm : List SValue → SValue
  | [] => .list []
  | head :: tail => .list [.symbol "cons", head, pinnedConsForm tail]

private theorem pinnedConsForm_eq (items : List SValue) :
    pinnedConsForm items =
      items.foldr (fun head tail => .list [.symbol "cons", head, tail]) (.list []) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [pinnedConsForm, List.foldr_cons, ih]

mutual
  /-- Execute the captured list actions after lexical recognition. For
  parentheses the ordinary `add-sexpr` branch emits the list unchanged;
  for brackets the reader applies `cons-form` before emitting it. -/
  def runPinnedActions : ReaderForm → SValue
    | .symbol name => .symbol name
    | .quoted text => .string text
    | .decimal number => .integer number
    | .parens children => .list (runPinnedChildren children)
    | .brackets children => pinnedConsForm (runPinnedChildren children)

  def runPinnedChildren : List ReaderForm → List SValue
    | [] => []
    | head :: tail => runPinnedActions head :: runPinnedChildren tail
end

mutual
  private theorem pinnedAction_agrees (form : ReaderForm) : runPinnedActions form = readForm form := by
    cases form with
    | symbol | quoted | decimal => rfl
    | parens items => exact congrArg SValue.list (pinnedChildren_agree items)
    | brackets items => simp only [runPinnedActions, readForm, pinnedChildren_agree items, pinnedConsForm_eq]

  private theorem pinnedChildren_agree (items : List ReaderForm) :
      runPinnedChildren items = readForms items := by
    cases items with
    | nil => rfl
    | cons head tail =>
      simp only [runPinnedChildren, readForms, pinnedAction_agrees head, pinnedChildren_agree tail]
end

def readPinnedForm (form : ReaderForm) : Option SValue :=
  if pinnedActions = expectedActions then some (runPinnedActions form) else none

theorem pinned_request_reads : readPinnedForm requestForm = some (wireValue snapshotWire) := by
  simp only [readPinnedForm, pinned_actions_match, ↓reduceIte, pinnedAction_agrees, request_form_reads]

theorem pinned_snapshot_reads :
    ∃ raw, readPinnedForm snapshotForm = some raw ∧ EvaluatesSnapshot raw (wireValue snapshotWire) := by
  refine ⟨readForm snapshotForm, ?_, ?_⟩
  · simp only [readPinnedForm, pinned_actions_match, ↓reduceIte, pinnedAction_agrees]
  · rw [← request_form_reads]
    exact snapshot_form_evaluates

/-- Tokens in the recognized transport fragment. Atom recognition is kept
separate from delimiter recognition and the ordered list actions. -/
inductive ReaderToken where
  | symbol (name : String)
  | quoted (text : String)
  | decimal (number : Int)
  | openParen | closeParen | openBracket | closeBracket

mutual
  def emitReaderTokens : ReaderForm → List ReaderToken → List ReaderToken
    | .symbol name, rest => .symbol name :: rest
    | .quoted text, rest => .quoted text :: rest
    | .decimal number, rest => .decimal number :: rest
    | .parens children, rest => .openParen :: emitReaderChildren children (.closeParen :: rest)
    | .brackets children, rest => .openBracket :: emitReaderChildren children (.closeBracket :: rest)

  def emitReaderChildren : List ReaderForm → List ReaderToken → List ReaderToken
    | [], rest => rest
    | child :: children, rest => emitReaderTokens child (emitReaderChildren children rest)
end

/-- A frame keeps completed children in reverse order until its matching
delimiter closes it. The empty stack accepts exactly one complete form. -/
inductive ReaderFrame where
  | parens (children : List ReaderForm)
  | brackets (children : List ReaderForm)

def finishReaderForm (form : ReaderForm) :
    List ReaderFrame → List ReaderForm → List ReaderFrame × List ReaderForm
  | [], root => ([], form :: root)
  | .parens children :: parents, root => (.parens (form :: children) :: parents, root)
  | .brackets children :: parents, root => (.brackets (form :: children) :: parents, root)

def recognizeReaderTokens :
    List ReaderToken → List ReaderFrame → List ReaderForm → Option ReaderForm
  | [], [], [root] => some root
  | [], _, _ => none
  | token :: rest, frames, root =>
    match token, frames with
    | .openParen, _ => recognizeReaderTokens rest (.parens [] :: frames) root
    | .openBracket, _ => recognizeReaderTokens rest (.brackets [] :: frames) root
    | .closeParen, .parens children :: parents =>
      let (frames, root) := finishReaderForm (.parens children.reverse) parents root
      recognizeReaderTokens rest frames root
    | .closeBracket, .brackets children :: parents =>
      let (frames, root) := finishReaderForm (.brackets children.reverse) parents root
      recognizeReaderTokens rest frames root
    | .closeParen, _ | .closeBracket, _ => none
    | .symbol name, _ =>
      let (frames, root) := finishReaderForm (.symbol name) frames root
      recognizeReaderTokens rest frames root
    | .quoted text, _ =>
      let (frames, root) := finishReaderForm (.quoted text) frames root
      recognizeReaderTokens rest frames root
    | .decimal number, _ =>
      let (frames, root) := finishReaderForm (.decimal number) frames root
      recognizeReaderTokens rest frames root

mutual
  private theorem recognizeEmitted (form : ReaderForm) (rest : List ReaderToken)
      (frames : List ReaderFrame) (root : List ReaderForm) :
      recognizeReaderTokens (emitReaderTokens form rest) frames root =
        recognizeReaderTokens rest (finishReaderForm form frames root).1
          (finishReaderForm form frames root).2 := by
    cases form with
    | symbol | quoted | decimal =>
      cases frames with
      | nil => rfl
      | cons frame _ => cases frame <;> rfl
    | parens items =>
      change recognizeReaderTokens (emitReaderChildren items (.closeParen :: rest))
        (.parens [] :: frames) root = _
      have step := recognizeChildren items (.closeParen :: rest) false [] frames root
      simp only [Bool.false_eq_true, ↓reduceIte] at step
      rw [step]
      simp only [List.reverse_reverse, List.append_nil, recognizeReaderTokens]
    | brackets items =>
      change recognizeReaderTokens (emitReaderChildren items (.closeBracket :: rest))
        (.brackets [] :: frames) root = _
      have step := recognizeChildren items (.closeBracket :: rest) true [] frames root
      simp only [↓reduceIte] at step
      rw [step]
      simp only [List.reverse_reverse, List.append_nil, recognizeReaderTokens]

  private theorem recognizeChildren (items : List ReaderForm) (rest : List ReaderToken)
      (brackets : Bool) (seen : List ReaderForm) (frames : List ReaderFrame) (root : List ReaderForm) :
      let frame := if brackets then ReaderFrame.brackets else ReaderFrame.parens
      recognizeReaderTokens (emitReaderChildren items rest) (frame seen :: frames) root =
        recognizeReaderTokens rest (frame (items.reverse ++ seen) :: frames) root := by
    cases items with
    | nil => rfl
    | cons child children =>
      cases brackets
      · simpa only [Bool.false_eq_true, ↓reduceIte, emitReaderChildren, recognizeEmitted child,
          finishReaderForm, List.reverse_cons, List.append_assoc, List.singleton_append] using
          recognizeChildren children rest false (child :: seen) frames root
      · simpa only [↓reduceIte, emitReaderChildren, recognizeEmitted child,
          finishReaderForm, List.reverse_cons, List.append_assoc, List.singleton_append] using
          recognizeChildren children rest true (child :: seen) frames root
end

def readPinnedTokens (tokens : List ReaderToken) : Option SValue :=
  (recognizeReaderTokens tokens [] []).bind readPinnedForm

private theorem readEmitted (form : ReaderForm) :
    readPinnedTokens (emitReaderTokens form []) = readPinnedForm form := by
  unfold readPinnedTokens
  have parsed : recognizeReaderTokens (emitReaderTokens form []) [] [] = some form :=
    recognizeEmitted form [] [] []
  rw [parsed]
  exact Option.bind_some form readPinnedForm

theorem pinned_request_tokens_read :
    readPinnedTokens (emitReaderTokens requestForm []) = some (wireValue snapshotWire) :=
  (readEmitted requestForm).trans pinned_request_reads

theorem pinned_snapshot_tokens_evaluate :
    ∃ raw, readPinnedTokens (emitReaderTokens snapshotForm []) = some raw ∧
      EvaluatesSnapshot raw (wireValue snapshotWire) := by
  rw [readEmitted]
  exact pinned_snapshot_reads

/-- Evaluate the inert constructor tree produced by the bracket action.
Lists other than `[]` and exact `cons` calls are rejected. -/
def evalSnapshotForm : SValue → Option SValue
  | .symbol name => some (.symbol name)
  | .integer number => some (.integer number)
  | .string text => some (.string text)
  | .list [] => some (.list [])
  | .list [.symbol "cons", head, tail] => do
      let value ← evalSnapshotForm head
      match ← evalSnapshotForm tail with
      | .list rest => some (.list (value :: rest))
      | _ => none
  | .list _ => none
termination_by form => sizeOf form

private theorem evalSnapshotForm_complete {form value : SValue}
    (evaluation : EvaluatesSnapshot form value) : evalSnapshotForm form = some value := by
  induction evaluation with
  | symbol | integer | string | nil => rw [evalSnapshotForm]
  | cons _ _ headIH tailIH =>
    rw [evalSnapshotForm, headIH, tailIH]
    rfl

theorem pinned_snapshot_tokens_read :
    (readPinnedTokens (emitReaderTokens snapshotForm [])).bind evalSnapshotForm =
      some (wireValue snapshotWire) := by
  obtain ⟨raw, read, evaluation⟩ := pinned_snapshot_tokens_evaluate
  rw [read, Option.bind_some]
  exact evalSnapshotForm_complete evaluation

def transportAtom (reversed : List UInt8) : Option ReaderToken :=
  let bytes := reversed.reverse
  match (["jb", "ja", "jo", "ji", "jnull", "jtrue", "jfalse"] : List String).find?
      (fun name => name.toUTF8.data.toList == bytes) with
  | some name => some (.symbol name)
  | none => do
    let digits := bytes.map UInt8.toNat
    if digits.isEmpty || (digits.length > 1 && digits.head? == some 48) then none
    else
      let n ← digits.foldlM (fun (n : Nat) digit =>
        if 48 ≤ digit ∧ digit ≤ 57 then some (10 * n + (digit - 48)) else none) 0
      if n < 256 then some (.decimal n) else none

def finishAtom (atom : List UInt8) (tokens : List ReaderToken) :
    Option (List ReaderToken) :=
  if atom.isEmpty then some tokens
  else (transportAtom atom).map (· :: tokens)

def delimiter : UInt8 → Option ReaderToken
  | 40 => some .openParen
  | 41 => some .closeParen
  | 91 => some .openBracket
  | 93 => some .closeBracket
  | _ => none

def lexTransport (bytes : List UInt8) (atom : List UInt8)
    (tokens : List ReaderToken) : Option (List ReaderToken) :=
  match bytes with
  | [] => (finishAtom atom tokens).map List.reverse
  | byte :: rest =>
    match delimiter byte with
    | some token => do
      let tokens ← finishAtom atom tokens
      lexTransport rest [] (token :: tokens)
    | none =>
      if byte == 32 || byte == 9 || byte == 10 || byte == 13 then do
        let tokens ← finishAtom atom tokens
        lexTransport rest [] tokens
      else lexTransport rest (byte :: atom) tokens

/-- Recognize ASCII transport tags and canonical byte numerals. This is
the restricted lexer, not a model of Shen's general atom reader. -/
def transportTokens (bytes : ByteArray) : Option (List ReaderToken) :=
  lexTransport bytes.data.toList [] []

def readRequestBytes (bytes : ByteArray) : Option SValue :=
  (transportTokens bytes).bind readPinnedTokens

def readSnapshotBytes (bytes : ByteArray) : Option SValue :=
  (readRequestBytes bytes).bind evalSnapshotForm

theorem request_bytes_read {bytes : ByteArray}
    (lexed : transportTokens bytes = some (emitReaderTokens requestForm [])) :
    readRequestBytes bytes = some (wireValue snapshotWire) := by
  unfold readRequestBytes
  rw [lexed, Option.bind_some]
  exact pinned_request_tokens_read

theorem snapshot_bytes_read {bytes : ByteArray}
    (lexed : transportTokens bytes = some (emitReaderTokens snapshotForm [])) :
    readSnapshotBytes bytes = some (wireValue snapshotWire) := by
  unfold readSnapshotBytes readRequestBytes
  rw [lexed, Option.bind_some]
  exact pinned_snapshot_tokens_read

example : readPinnedTokens [.openParen, .closeBracket] = none := rfl
example : readPinnedTokens [.openParen, .closeParen, .symbol "jnull"] = none := rfl
example : readRequestBytes "(jb (65))".toUTF8 =
    some (.list [.symbol "jb", .list [.integer 65]]) := by cbv
example : readSnapshotBytes "[jb [65]]".toUTF8 =
    some (.list [.symbol "jb", .list [.integer 65]]) := by cbv
example : readRequestBytes "(jb (256))".toUTF8 = none := by cbv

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

/-- The modeled reader result discharges the codec's structural reader premise.
This does not assert that the native parser implements `readForm`. -/
theorem modeled_request_decoder_agrees
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      (fun _ => readForm requestForm) external LynxTest.ShenSelfKillSingle.snapshot :=
  snapshot_decoder_agrees _ external request_form_reads clause valid convert

/-- The bracket snapshot needs only the reader result before evaluation
and the constructor evaluation judgment; agreement of its final value
with the request is derived rather than assumed. -/
theorem bracket_snapshot_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (raw : SValue)
    (readSnapshot : raw = readForm snapshotForm)
    (evalSnapshot : EvaluatesSnapshot raw (wireArgument snapshotWire))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  subst raw
  apply snapshot_decoder_agrees _ external _ clause valid convert
  exact (snapshot_evaluation_unique evalSnapshot snapshot_form_evaluates).trans request_form_reads

/-- Once the pinned clause execution is related to `readPinnedForm` on the
recognized request, no independent structural wire hypothesis is needed. -/
theorem pinned_request_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (read : readPinnedForm requestForm = some (wireArgument snapshotWire))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot :=
  snapshot_decoder_agrees _ external (Option.some.inj (read.symm.trans pinned_request_reads))
    clause valid convert

theorem pinned_snapshot_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue) (raw : SValue)
    (read : readPinnedForm snapshotForm = some raw)
    (evaluate : EvaluatesSnapshot raw (wireArgument snapshotWire))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  obtain ⟨expected, parsed, evaluation⟩ := pinned_snapshot_reads
  have same := Option.some.inj (read.symm.trans parsed)
  subst raw
  exact snapshot_decoder_agrees _ external (snapshot_evaluation_unique evaluate evaluation)
    clause valid convert

/-- Once the exact byte input is linked to the emitted tokens and the
native result to execution of this fragment, no structural reader premise
is needed by the decoder. -/
theorem byte_reader_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    {bytes : ByteArray}
    (read :
      (transportTokens bytes = some (emitReaderTokens requestForm []) ∧
        readRequestBytes bytes = some (wireArgument snapshotWire)) ∨
      (transportTokens bytes = some (emitReaderTokens snapshotForm []) ∧
        readSnapshotBytes bytes = some (wireArgument snapshotWire)))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  apply snapshot_decoder_agrees _ external _ clause valid convert
  rcases read with ⟨lexed, result⟩ | ⟨lexed, result⟩
  · exact Option.some.inj (result.symm.trans (request_bytes_read lexed))
  · exact Option.some.inj (result.symm.trans (snapshot_bytes_read lexed))

end LynxTest.ShenSelfKillReader

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReader
