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
  deriving BEq, ReflBEq, LawfulBEq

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

/-- Return the reader's top-level forms before `sd.one` checks the count.
In this fragment there are no splice expressions. -/
def unprocessedTransportRead (tokens : List ReaderToken) : Option (List SValue) :=
  (readPinnedTokens tokens).map fun value => [value]

def selectInertForm : List SValue → Option SValue
  | [only] => some only
  | _ => none

private theorem selectUnprocessed (tokens : List ReaderToken) :
    (unprocessedTransportRead tokens).bind selectInertForm = readPinnedTokens tokens := by
  unfold unprocessedTransportRead
  cases readPinnedTokens tokens <;> rfl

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

/-- Execute the compiled snapshot's constructor fragment through a supplied
`cons` primitive. The result type only represents proper lists, so the
primitive contract is needed only when its second operand is a list. -/
def evalSnapshotWithCons (cons : SValue → SValue → Option SValue) : SValue → Option SValue
  | .symbol name => some (.symbol name)
  | .integer number => some (.integer number)
  | .string text => some (.string text)
  | .list [] => some (.list [])
  | .list [.symbol "cons", head, tail] => do
      let head ← evalSnapshotWithCons cons head
      let tail ← evalSnapshotWithCons cons tail
      cons head tail
  | .list _ => none
termination_by form => sizeOf form

theorem evalSnapshotWithCons_agrees
    (cons : SValue → SValue → Option SValue)
    (consList : ∀ head tail, cons head (.list tail) = some (.list (head :: tail)))
    {form value : SValue} (evaluation : EvaluatesSnapshot form value) :
    evalSnapshotWithCons cons form = some value := by
  induction evaluation with
  | symbol | integer | string | nil => rw [evalSnapshotWithCons]
  | cons _ _ headIH tailIH =>
    rw [evalSnapshotWithCons, headIH, tailIH]
    exact consList _ _

def transportAtom (reversed : List UInt8) : Option ReaderToken :=
  match reversed.reverse with
  | [106, 98] => some (.symbol "jb")
  | [106, 97] => some (.symbol "ja")
  | [106, 111] => some (.symbol "jo")
  | [106, 105] => some (.symbol "ji")
  | [106, 110, 117, 108, 108] => some (.symbol "jnull")
  | [106, 116, 114, 117, 101] => some (.symbol "jtrue")
  | [106, 102, 97, 108, 115, 101] => some (.symbol "jfalse")
  | bytes => do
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

def lexTransportChunk (bytes : List UInt8) (atom : List UInt8)
    (tokens : List ReaderToken) : Option (List UInt8 × List ReaderToken) :=
  match bytes with
  | [] => some (atom, tokens)
  | byte :: rest =>
    match delimiter byte with
    | some token => do
      let tokens ← finishAtom atom tokens
      lexTransportChunk rest [] (token :: tokens)
    | none =>
      if byte == 32 || byte == 9 || byte == 10 || byte == 13 then do
        let tokens ← finishAtom atom tokens
        lexTransportChunk rest [] tokens
      else lexTransportChunk rest (byte :: atom) tokens

def lexTransport (bytes : List UInt8) (atom : List UInt8)
    (tokens : List ReaderToken) : Option (List ReaderToken) := do
  let (atom, tokens) ← lexTransportChunk bytes atom tokens
  (finishAtom atom tokens).map List.reverse

theorem lexTransportChunk_append (left right atom : List UInt8) (tokens : List ReaderToken) :
    lexTransportChunk (left ++ right) atom tokens =
      (lexTransportChunk left atom tokens).bind (fun (atom, tokens) =>
        lexTransportChunk right atom tokens) := by
  induction left generalizing atom tokens with
  | nil => rfl
  | cons byte left ih =>
    simp only [List.cons_append, lexTransportChunk]
    cases delimiter byte
    · by_cases space : (byte == 32 || byte == 9 || byte == 10 || byte == 13) = true
      · simp only [space, ↓reduceIte]
        cases finishAtom atom tokens <;> simp_all
      · have noSpace : (byte == 32 || byte == 9 || byte == 10 || byte == 13) = false :=
          Bool.eq_false_iff.mpr space
        simpa only [noSpace, Bool.false_eq_true, ↓reduceIte] using ih (byte :: atom) tokens
    · cases finishAtom atom tokens <;> simp_all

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

meta section
open Lean Elab Term

-- Reify the actual source bytes into literal data at elaboration time,
-- as the single-law JSON fixture is reified in ShenSelfKillSingle.
elab "embeddedSnapshotLiteral" mode:ident : term => do
  let source := include_str "../../Shen/shen/self_kill_single_generated.shen"
  let header := "\\\\ Generated by generate_self_kill_single.py; isolated probe, never verified.\n" ++
    "(define scx.single-snapshot\n  _ -> "
  unless source.startsWith header && source.endsWith ")\n" do
    throwError "unexpected generated self-kill snapshot definition"
  let literal := ((source.drop header.length).dropEnd 2).toString.toUTF8.data.toList
  let bytes := if mode.getId == `request then literal.map fun b =>
    if b == 91 then 40 else if b == 93 then 41 else b
    else literal
  let chunks := (List.range ((bytes.length + 127) / 128)).map fun i =>
    toExpr ((bytes.drop (128 * i)).take 128)
  pure (← Lean.Meta.mkListLit (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) chunks)
end

set_option maxRecDepth 4096 in
noncomputable def embeddedSnapshotChunks : List (List UInt8) := embeddedSnapshotLiteral snapshot
set_option maxRecDepth 4096 in
noncomputable def parenthesizedRequestChunks : List (List UInt8) := embeddedSnapshotLiteral request

noncomputable def embeddedSnapshotBytes : ByteArray := ⟨embeddedSnapshotChunks.flatten.toArray⟩

/-- The runner uses the same normalized payload with parentheses in place
of brackets. The source audit checks this against the actual runner output. -/
noncomputable def parenthesizedRequestBytes : ByteArray := ⟨parenthesizedRequestChunks.flatten.toArray⟩

def lexChunks (chunks : List (List UInt8)) (atom : List UInt8) (tokens : List ReaderToken) :
    Option (List ReaderToken) :=
  match chunks with
  | [] => (finishAtom atom tokens).map List.reverse
  | bytes :: more => do
    let (atom, tokens) ← lexTransportChunk bytes atom tokens
    lexChunks more atom tokens

private theorem lexFlatten (chunks : List (List UInt8)) (atom : List UInt8) (tokens : List ReaderToken) :
    lexTransport chunks.flatten atom tokens = lexChunks chunks atom tokens := by
  induction chunks generalizing atom tokens with
  | nil => rfl
  | cons bytes more ih =>
    unfold lexTransport
    simp only [List.flatten_cons, lexTransportChunk_append, lexChunks]
    cases h : lexTransportChunk bytes atom tokens with
    | none => rfl
    | some state =>
      obtain ⟨atom, tokens⟩ := state
      exact ih atom tokens

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
theorem exact_snapshot_tokens :
    transportTokens embeddedSnapshotBytes = some (emitReaderTokens snapshotForm []) := by
  change lexTransport embeddedSnapshotChunks.flatten [] [] = _
  rw [lexFlatten]
  apply beq_iff_eq.mp
  cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
theorem exact_request_tokens :
    transportTokens parenthesizedRequestBytes = some (emitReaderTokens requestForm []) := by
  change lexTransport parenthesizedRequestChunks.flatten [] [] = _
  rw [lexFlatten]
  apply beq_iff_eq.mp
  cbv

def readRequestForms (bytes : ByteArray) : Option (List SValue) :=
  (transportTokens bytes).bind unprocessedTransportRead

theorem exact_unprocessed_request :
    readRequestForms parenthesizedRequestBytes = some [wireValue snapshotWire] := by
  rw [readRequestForms, exact_request_tokens, Option.bind_some, unprocessedTransportRead,
    pinned_request_tokens_read]
  rfl

theorem select_request_forms (bytes : ByteArray) :
    (readRequestForms bytes).bind selectInertForm = readRequestBytes bytes := by
  unfold readRequestForms readRequestBytes
  cases transportTokens bytes with
  | none => rfl
  | some tokens => exact selectUnprocessed tokens

/-- The parenthesis and atom branches of `shen.<s-exprs>` on tokenized
transport. The pair has the same order as `shen.comb`: remaining input,
then parsed forms. A close delimiter ends a sequence without consuming it. -/
def parseRequestSequenceWith {α : Type} (token : α → ReaderToken) :
    Nat → List α → Option (List α × List SValue)
  | 0, _ => none
  | fuel + 1, input =>
    let prepend value rest := do
      let (residue, values) ← parseRequestSequenceWith token fuel rest
      pure (residue, value :: values)
    match input with
    | [] => some ([], [])
    | head :: rest =>
      match token head with
      | .closeParen => some (input, [])
      | .openParen => do
        let (residue, children) ← parseRequestSequenceWith token fuel rest
        let close :: after := residue | none
        if token close == .closeParen then prepend (.list children) after else none
      | .symbol name => prepend (.symbol name) rest
      | .decimal value => prepend (.integer value) rest
      | .quoted text => prepend (.string text) rest
      | _ => none

abbrev parseRequestSequence := parseRequestSequenceWith id

/-- Size the proof's fuel using the emitted syntax, without evaluating the
parser on the entire request in the kernel. -/
private theorem parseEmittedRequestSequence (values : List SValue) (rest : List ReaderToken)
    (ends : rest = [] ∨ ∃ tail, rest = .closeParen :: tail)
    (fuel : Nat) (enough : sizeOf values < fuel) :
    parseRequestSequence fuel (emitReaderChildren (readerForms false values) rest) =
      some (rest, values) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases values with
    | nil =>
      rcases ends with rfl | ⟨_, rfl⟩ <;> rfl
    | cons value values =>
      have tailEnough : sizeOf values < fuel := by
        simp only [List.cons.sizeOf_spec] at enough
        omega
      have tail := parseEmittedRequestSequence values rest ends fuel tailEnough
      cases value with
      | symbol | integer | string =>
        simp only [readerForms, emitReaderChildren, readerForm, emitReaderTokens,
          parseRequestSequenceWith, id, tail]
        rfl
      | list children =>
        have childrenEnough : sizeOf children < fuel := by
          simp only [List.cons.sizeOf_spec, SValue.list.sizeOf_spec] at enough
          omega
        have childrenParsed : parseRequestSequenceWith id fuel
            (emitReaderChildren (readerForms false children)
              (.closeParen :: emitReaderChildren (readerForms false values) rest)) =
            some (.closeParen :: emitReaderChildren (readerForms false values) rest, children) :=
          parseEmittedRequestSequence children
            (.closeParen :: emitReaderChildren (readerForms false values) rest)
            (Or.inr ⟨_, rfl⟩) fuel childrenEnough
        simp only [readerForms, emitReaderChildren, readerForm, Bool.false_eq_true, ↓reduceIte,
          emitReaderTokens, parseRequestSequenceWith, id]
        rw [childrenParsed]
        change (parseRequestSequence fuel (emitReaderChildren (readerForms false values) rest)).bind
          (fun (residue, values) => some (residue, .list children :: values)) = _
        rw [tail]
        rfl
termination_by fuel
decreasing_by all_goals simp_wf; omega

/-- The success branch of the pinned YACC `compile`: reject a parse failure
or leftover input, otherwise return the output component of `shen.comb`. -/
def finishRequestParse {α : Type} (result : Option (List α × List SValue)) : Option (List SValue) :=
  match result with
  | some ([], forms) => some forms
  | _ => none

example : finishRequestParse (some ([ReaderToken.closeParen], [])) = none := rfl

def runRequestParser (fuel : Nat) (bytes : ByteArray) : Option (List SValue) :=
  finishRequestParse ((transportTokens bytes).bind (parseRequestSequence fuel))

theorem exact_request_parse_result (fuel : Nat) (enough : sizeOf [wireValue snapshotWire] < fuel) :
    (transportTokens parenthesizedRequestBytes).bind (parseRequestSequence fuel) =
      some ([], [wireValue snapshotWire]) := by
  rw [exact_request_tokens, Option.bind_some]
  exact parseEmittedRequestSequence [wireValue snapshotWire] [] (Or.inl rfl) fuel enough

theorem exact_request_compile_result (fuel : Nat) (enough : sizeOf [wireValue snapshotWire] < fuel) :
    runRequestParser fuel parenthesizedRequestBytes = some [wireValue snapshotWire] := by
  rw [runRequestParser, exact_request_parse_result fuel enough]
  rfl

noncomputable def requestParserFuel : Nat := sizeOf [wireValue snapshotWire] + 1

set_option maxRecDepth 100000 in
private theorem exact_request_parser :
    runRequestParser requestParserFuel parenthesizedRequestBytes = some [wireValue snapshotWire] :=
  exact_request_compile_result requestParserFuel (Nat.lt_succ_self (sizeOf [wireValue snapshotWire]))

/-- Byte offset of the unconsumed input if the sequence stops at this token. -/
structure RequestLexeme where
  token : ReaderToken
  offset : Nat

private structure RequestScan where
  offset : Nat := 0
  reversedAtom : List UInt8 := []
  reversedLexemes : List RequestLexeme := []

private def requestDigit (byte : UInt8) : Bool := 48 ≤ byte.toNat && byte.toNat ≤ 57

private def requestLowercase (byte : UInt8) : Bool := 97 ≤ byte.toNat && byte.toNat ≤ 122

/-- Restricted `shen.<atom>`: an unsigned integer or an ordinary symbol.
The exact input contains only complete runs of digits or lowercase letters.
Reject other runs rather than modeling fallback, interning special symbols,
or parsing a numeric prefix of a more general atom. -/
private def readRequestAtom (atom : List UInt8) : Option ReaderToken := do
  let head :: tail := atom | none
  if requestDigit head then
    if tail.all requestDigit then
      some (.decimal (atom.foldl (fun n byte => 10 * n + (byte.toNat - 48)) 0 : Nat))
    else none
  else if atom.all requestLowercase then
    some (.symbol (String.ofList (atom.map fun byte => Char.ofNat byte.toNat)))
  else none

private def flushRequestAtom (state : RequestScan) : Option RequestScan :=
  if state.reversedAtom.isEmpty then some state
  else do
    let token ← readRequestAtom state.reversedAtom.reverse
    pure { state with
      reversedAtom := []
      reversedLexemes := ⟨token, state.offset - state.reversedAtom.length⟩ :: state.reversedLexemes }

/-- Consume one byte in the parenthesis, atom, or whitespace fragment.
Offsets refer to the original byte stream, including skipped whitespace. -/
private def scanRequestByte (state : RequestScan) (byte : UInt8) : Option RequestScan := do
  let delimiter :=
    if byte == 40 then some ReaderToken.openParen
    else if byte == 41 then some ReaderToken.closeParen else none
  let next := state.offset + 1
  match delimiter with
  | some token =>
    let flushed ← flushRequestAtom state
    pure { flushed with
      offset := next
      reversedLexemes := ⟨token, state.offset⟩ :: flushed.reversedLexemes }
  | none =>
    if byte == 32 || byte == 13 || byte == 10 || byte == 9 then
      (flushRequestAtom state).map fun state => { state with offset := next }
    else
      some { state with offset := next, reversedAtom := byte :: state.reversedAtom }

private def finishRequestScan (state : RequestScan) : Option (List RequestLexeme) :=
  (flushRequestAtom state).map fun state => state.reversedLexemes.reverse

private def scanRequestChunks (chunks : List (List UInt8)) (state : RequestScan) :
    Option (List RequestLexeme) :=
  match chunks with
  | [] => finishRequestScan state
  | bytes :: rest => (bytes.foldlM scanRequestByte state).bind (scanRequestChunks rest)

private theorem scanRequestChunks_eq (chunks : List (List UInt8)) (state : RequestScan) :
    (chunks.flatten.foldlM scanRequestByte state).bind finishRequestScan =
      scanRequestChunks chunks state := by
  induction chunks generalizing state with
  | nil => rfl
  | cons bytes chunks ih =>
    simp only [List.flatten_cons, List.foldlM_append, scanRequestChunks]
    cases h : bytes.foldlM scanRequestByte state with
    | none => rfl
    | some state => exact ih state

private def scanRequestBytes (bytes : ByteArray) : Option (List RequestLexeme) :=
  (bytes.data.toList.foldlM scanRequestByte {}).bind finishRequestScan

/-- Project the byte scanner's token stream for readers that track their
own remainder. -/
@[no_expose] def scanRequestTokens (bytes : ByteArray) : Option (List ReaderToken) :=
  (scanRequestBytes bytes).map (List.map RequestLexeme.token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
private theorem exact_request_byte_tokens :
    (scanRequestBytes parenthesizedRequestBytes).map (List.map RequestLexeme.token) =
      some (emitReaderTokens requestForm []) := by
  change ((parenthesizedRequestChunks.flatten.foldlM scanRequestByte {}).bind
    finishRequestScan).map (List.map RequestLexeme.token) = _
  rw [scanRequestChunks_eq]
  apply beq_iff_eq.mp
  cbv

theorem exact_request_scan_tokens :
    scanRequestTokens parenthesizedRequestBytes = some (emitReaderTokens requestForm []) :=
  exact_request_byte_tokens

private theorem parseRequestSequence_map {α : Type} (token : α → ReaderToken)
    (fuel : Nat) (input : List α) :
    (parseRequestSequenceWith token fuel input).map (fun (rest, forms) => (rest.map token, forms)) =
      parseRequestSequence fuel (input.map token) := by
  induction fuel generalizing input with
  | zero => rfl
  | succ fuel ih =>
    cases input with
    | nil => rfl
    | cons head tail =>
      simp only [List.map_cons, parseRequestSequenceWith, id]
      split
      all_goals try rfl
      all_goals rw [show parseRequestSequenceWith id fuel (tail.map token) = _ from (ih tail).symm]
      all_goals
        cases parseRequestSequenceWith token fuel tail with
        | none => rfl
        | some parsed =>
          first
          | rfl
          | obtain ⟨rest, forms⟩ := parsed
            cases rest with
            | nil => rfl
            | cons close after =>
              change (Option.map _ (if token close == .closeParen then _ else none)) =
                (if token close == .closeParen then _ else none)
              split
              · rw [show parseRequestSequenceWith id fuel (after.map token) = _ from (ih after).symm]
                cases parseRequestSequenceWith token fuel after <;> rfl
              · rfl

/-- Execute the restricted byte grammar, retaining the original byte suffix
when the parser stops at a close delimiter. -/
@[no_expose] def parseRequestBytes (fuel : Nat) (bytes : ByteArray) :
    Option (List UInt8 × List SValue) := do
  let lexemes ← scanRequestBytes bytes
  let (residue, forms) ← parseRequestSequenceWith RequestLexeme.token fuel lexemes
  let remaining := match residue with
    | [] => []
    | next :: _ => bytes.data.toList.drop next.offset
  pure (remaining, forms)

set_option maxRecDepth 100000 in
theorem exact_request_byte_parse (fuel : Nat) (enough : sizeOf [wireValue snapshotWire] < fuel) :
    parseRequestBytes fuel parenthesizedRequestBytes = some ([], [wireValue snapshotWire]) := by
  have parsed := exact_request_parse_result fuel enough
  rw [exact_request_tokens, Option.bind_some] at parsed
  unfold parseRequestBytes
  have tokens := exact_request_byte_tokens
  cases h : scanRequestBytes parenthesizedRequestBytes with
  | none => rw [h] at tokens; contradiction
  | some lexemes =>
    have same := parseRequestSequence_map RequestLexeme.token fuel lexemes
    rw [h] at tokens
    have tokens : lexemes.map RequestLexeme.token = emitReaderTokens requestForm [] :=
      Option.some.inj tokens
    rw [tokens, parsed] at same
    cases hparse : parseRequestSequenceWith RequestLexeme.token fuel lexemes with
    | none => rw [hparse] at same; contradiction
    | some result =>
      obtain ⟨residue, forms⟩ := result
      rw [hparse] at same
      cases residue with
      | nil =>
        cases same
        change (parseRequestSequenceWith RequestLexeme.token fuel lexemes).bind
          (fun (residue, forms) =>
            some (match residue with
              | [] => []
              | next :: _ => parenthesizedRequestBytes.data.toList.drop next.offset, forms)) = _
        rw [hparse]
        rfl
      | cons => cases same

example : parseRequestBytes 8 " (jb (65))  ) ".toUTF8 =
    some (") ".toUTF8.data.toList, [.list [.symbol "jb", .list [.integer 65]]]) := by cbv

def runRequestByteParser (fuel : Nat) (bytes : ByteArray) : Option (List SValue) :=
  finishRequestParse (parseRequestBytes fuel bytes)

set_option maxRecDepth 100000 in
theorem exact_request_byte_compile :
    runRequestByteParser requestParserFuel parenthesizedRequestBytes =
      runRequestParser requestParserFuel parenthesizedRequestBytes := by
  rw [runRequestByteParser,
    exact_request_byte_parse requestParserFuel (Nat.lt_succ_self (sizeOf [wireValue snapshotWire])),
    exact_request_parser]
  rfl

meta section
open Lean Elab Term

elab "driverReadPrefix" : term => do
  let source := include_str "../../Shen/shen/driver.shen"
  let leading :: _ := source.splitOn "(define sd.certificate\n"
    | throwError "missing sd.certificate in driver.shen"
  unless leading != source do
    throwError "missing sd.certificate in driver.shen"
  pure (toExpr leading)
end

def driverReadSource : String := driverReadPrefix

def driverReadClauses : String :=
  "(define sd.one\n  [Only] -> Only\n  _ -> (simple-error \"expected exactly one inert data form\"))\n\n" ++
  "(define sd.read\n  Path -> (sd.one (read-from-string-unprocessed (read-file-as-string Path))))\n\n"

def driverReadSourceMatches : Bool :=
  let leading := "\\\\ Portable inert-data runner. The only executable code is the fixed checker.\n" ++
    "\\\\ Both paths arrive as UTF-8 byte lists; program strings use lj.decode-json.\n\n" ++
    "(define sd.slurp\n  Stream Acc ->\n    (let Byte (read-byte Stream)\n" ++
    "      (if (= Byte -1) (reverse Acc) (sd.slurp Stream [Byte | Acc]))))\n\n" ++
    "(define sd.string\n  [] -> \"\"\n  [Code | More] -> (cn (n->string Code) (sd.string More)))\n\n"
  driverReadSource == leading ++ driverReadClauses

set_option maxRecDepth 100000 in
/-- Check the exact driver handoff that this model interprets. -/
theorem driver_read_source_exact : driverReadSourceMatches = true := by decide +kernel

def runDriverRead (readFile : String → Option ByteArray)
    (readForms : ByteArray → Option (List SValue)) (path : String) : Option SValue :=
  if driverReadSourceMatches then do
    let bytes ← readFile path
    let forms ← readForms bytes
    selectInertForm forms
  else none

set_option maxRecDepth 100000 in
theorem exact_request_driver_read
    (readFile : String → Option ByteArray) (path : String)
    (file : readFile path = some parenthesizedRequestBytes) :
    runDriverRead readFile (runRequestByteParser requestParserFuel) path =
      some (wireValue snapshotWire) := by
  rw [runDriverRead, driver_read_source_exact, ite_eq_left rfl, file]
  change (runRequestByteParser requestParserFuel parenthesizedRequestBytes).bind selectInertForm = _
  rw [exact_request_byte_compile, exact_request_parser]
  rfl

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

/-- The exact inputs supply their token streams without a lexing
hypothesis. Agreement of the native result with the model is separate. -/
theorem byte_reader_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (read :
      readRequestBytes parenthesizedRequestBytes = some (wireArgument snapshotWire) ∨
      readSnapshotBytes embeddedSnapshotBytes = some (wireArgument snapshotWire))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  apply snapshot_decoder_agrees _ external _ clause valid convert
  rcases read with result | result
  · exact Option.some.inj (result.symm.trans (request_bytes_read exact_request_tokens))
  · exact Option.some.inj (result.symm.trans (snapshot_bytes_read exact_snapshot_tokens))

/-- Derive the decoder's reader premise by executing the restricted parser
and the source-linked driver. Native execution correspondence is separate. -/
theorem request_driver_decoder_agrees
    (readFile : String → Option ByteArray)
    (path : String) (external : String → List SValue → Option SValue)
    (file : readFile path = some parenthesizedRequestBytes)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    ∃ value, runDriverRead readFile (runRequestByteParser requestParserFuel) path =
      some value ∧
      LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
        (fun _ => value) external LynxTest.ShenSelfKillSingle.snapshot :=
  ⟨wireValue snapshotWire, exact_request_driver_read readFile path file,
    snapshot_decoder_agrees _ external rfl clause valid convert⟩

/-- The compiled snapshot obtains the decoder's wire from the lowered body
and the primitive contract, without assuming equality of final reader
values. Linking the shipped compiler and native `cons` to this execution
model remains separate. -/
theorem compiled_snapshot_decoder_agrees (wireArgument : Wire ByteArray → SValue)
    (external : String → List SValue → Option SValue)
    (cons : SValue → SValue → Option SValue)
    (consList : ∀ head tail, cons head (.list tail) = some (.list (head :: tail)))
    (compiledBody : SValue)
    (body : readRequestBytes embeddedSnapshotBytes = some compiledBody)
    (execute : evalSnapshotWithCons cons compiledBody = some (wireArgument snapshotWire))
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (valid : ∀ bytes, external "lj.utf8?" [byteArgument bytes] = some (.symbol "true"))
    (convert : ∀ bytes,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
      wireArgument external LynxTest.ShenSelfKillSingle.snapshot := by
  obtain ⟨raw, parsed, evaluation⟩ := pinned_snapshot_tokens_evaluate
  have readBody : readRequestBytes embeddedSnapshotBytes = some raw := by
    unfold readRequestBytes
    rw [exact_snapshot_tokens, Option.bind_some]
    exact parsed
  have same := Option.some.inj (body.symm.trans readBody)
  subst compiledBody
  exact snapshot_decoder_agrees _ external
    (Option.some.inj (execute.symm.trans (evalSnapshotWithCons_agrees cons consList evaluation)))
    clause valid convert

end LynxTest.ShenSelfKillReader

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillReader
