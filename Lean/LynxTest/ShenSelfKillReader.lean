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

end LynxTest.ShenSelfKillReader

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReader
