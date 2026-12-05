module

public import LynxTest.ShenSelfKillReader
public import LynxTest.ShenCodecBytes
meta import LynxTest.ProofAudit

/-! Interpret the generated reader's ordered branch dispatcher and its
helpers over the checked byte scanner's token stream. Leaf recognizers
operate on tokens; recursive sequence calls suspend the interpreter. -/
namespace LynxTest.ShenReaderKLambda

open Lynx.Shen.GeneratedShenSyntax LynxTest.ShenSelfKillReader LynxTest.ShenCodecDecoder

private inductive Tree where
  | atom (text : String)
  | list (items : List Tree)

private inductive Code where
  | atom (text : String)
  | integer (value : Int)
  | text (value : String)
  | empty
  | bind (name : String) (rhs body : Code)
  | branch (test yes no : Code)
  | call0 (name : String)
  | call1 (name : String) (arg : Code)
  | call2 (name : String) (left right : Code)
  | call3 (name : String) (first second third : Code)
  | apply1 (fn arg : Code)
  | sequence (first second : Code)
  -- Only the successful small-integer arithmetic path is modeled.
  | trapSuccess (body : Code)

meta section
open Lean Elab Term

private partial def treeExpr : Tree → MetaM Expr
  | .atom name =>
    if let some n := name.toInt? then
      pure (mkApp (mkConst ``Code.integer) (toExpr n))
    else if name == "\"parse failure\\x0a\"" then
      pure (mkApp (mkConst ``Code.text) (toExpr "parse failure\n"))
    else if name == "\"\"" || name == "\"<>\"" then
      pure (mkApp (mkConst ``Code.text) (toExpr ((name.drop 1).dropEnd 1).toString))
    else pure (mkApp (mkConst ``Code.atom) (toExpr name))
  | .list [] => pure (mkConst ``Code.empty)
  | .list [.atom "let", .atom name, rhs, body] =>
    return mkApp3 (mkConst ``Code.bind) (toExpr name) (← treeExpr rhs) (← treeExpr body)
  | .list [.atom "if", test, yes, no] =>
    return mkApp3 (mkConst ``Code.branch) (← treeExpr test) (← treeExpr yes) (← treeExpr no)
  | .list [.atom "and", left, right] =>
    treeExpr (.list [.atom "if", left, right, .atom "false"])
  | .list [.atom "or", left, right] =>
    treeExpr (.list [.atom "if", left, .atom "true", right])
  | .list [.atom "cond", .list [test, yes], .list [.atom "true", no]] =>
    treeExpr (.list [.atom "if", test, yes, no])
  | .list [.atom "trap-error", body, .list [.atom "lambda", .atom _, _]] =>
    return mkApp (mkConst ``Code.trapSuccess) (← treeExpr body)
  | .list [.atom "lambda", .atom param, .list [.atom "shen.<s-exprs>", .atom arg]] =>
    if param == arg then pure (mkApp (mkConst ``Code.atom) (toExpr "shen.<s-exprs>"))
    else throwError "unexpected reader grammar lambda"
  | .list [.atom "do", first, second] =>
    return mkApp2 (mkConst ``Code.sequence) (← treeExpr first) (← treeExpr second)
  | .list [.atom name] => pure (mkApp (mkConst ``Code.call0) (toExpr name))
  | .list [.atom name, arg] =>
    if name.startsWith "V" then
      return mkApp2 (mkConst ``Code.apply1) (← treeExpr (.atom name)) (← treeExpr arg)
    else
      return mkApp2 (mkConst ``Code.call1) (toExpr name) (← treeExpr arg)
  | .list [.atom name, left, right] =>
    return mkApp3 (mkConst ``Code.call2) (toExpr name) (← treeExpr left) (← treeExpr right)
  | .list [.atom name, first, second, third] =>
    return mkApp4 (mkConst ``Code.call3) (toExpr name) (← treeExpr first) (← treeExpr second) (← treeExpr third)
  | _ => throwError "unsupported expression in the pinned sequence dispatcher"

private def readTree (fuel : Nat) (stack : List (List Tree)) :
    List String → Option Tree
  | [] => match stack with
    | [[tree]] => some tree
    | _ => none
  | token :: rest => match fuel, stack with
    | n + 1, current :: parents =>
      if token == "(" then readTree n ([] :: stack) rest
      else if token == ")" then
        match parents with
        | parent :: ancestors => readTree n ((Tree.list current.reverse :: parent) :: ancestors) rest
        | [] => none
      else readTree n ((.atom token :: current) :: parents) rest
    | _, _ => none

private def readDefinition (source : String) : TermElabM (String × List String × Tree) := do
  -- Keep the pinned error literal together while splitting the surrounding code.
  let spaced := ((source.replace "\"parse failure\\x0a\"" "\"parse_failure\\x0a\"").replace "(" " ( ").replace ")" " ) "
  let tokens := (spaced.splitOn " ").map String.trimAscii |>.filter (! ·.isEmpty)
  let some (.list [.atom "defun", .atom name, .list params, body]) :=
    readTree tokens.length [[]] (tokens.map fun t => t.toString.replace "\"parse_failure\\x0a\"" "\"parse failure\\x0a\"")
    | throwError "invalid pinned reader definition"
  let params ← params.mapM fun
    | .atom param => pure param
    | _ => throwError "invalid parameter in {name}"
  return (name, params, body)

elab "pinnedSequenceBody" : term => do
  let ("shen.<s-exprs>", ["V2680"], body) ←
    readDefinition (include_str "../../Shen/tests/fixtures/pinned_reader_sequence.kl.txt")
    | throwError "unexpected sequence dispatcher signature"
  treeExpr body

elab "pinnedReaderHelpers" : term => do
  let source := include_str "../../Shen/tests/fixtures/pinned_reader_helpers.kl.txt"
  let defs ← ((source.splitOn "\n").filter (! ·.isEmpty)).mapM readDefinition
  let type ← elabTerm (← `(String × (List String × Code))) none
  let entries ← defs.mapM fun (name, params, body) => do
    let fn ← Meta.mkAppM ``Prod.mk #[toExpr params, ← treeExpr body]
    Meta.mkAppM ``Prod.mk #[toExpr name, fn]
  Meta.mkListLit type entries

elab "pinnedCompileBody" : term => do
  let ("compile", ["V112", "V113"], body) ←
    readDefinition (include_str "../../Shen/tests/fixtures/pinned_reader_compile.kl.txt")
    | throwError "unexpected compile signature"
  treeExpr body

elab "pinnedUnprocessedBody" : term => do
  let ("read-from-string-unprocessed", ["V2600"], body) ←
    readDefinition (include_str "../../Shen/tests/fixtures/pinned_reader_unprocessed.kl.txt")
    | throwError "unexpected unprocessed reader signature"
  treeExpr body

elab "pinnedConversionBody" name:str : term => do
  let source := include_str "../../Shen/tests/fixtures/pinned_reader_conversion.kl.txt"
  let defs ← ((source.splitOn "\n").filter (! ·.isEmpty)).mapM readDefinition
  let some (_, _, body) := defs.find? (fun (fn, _, _) => fn == name.getString)
    | throwError "missing conversion definition"
  treeExpr body
end

private def sequenceBody : Code := pinnedSequenceBody
private def compileBody : Code := pinnedCompileBody
private def unprocessedBody : Code := pinnedUnprocessedBody
private def stringBytesBody : Code := pinnedConversionBody "shen.str->bytes"
private def bufferListBody : Code := pinnedConversionBody "shen-jit.buffer->list"
private def helperBodies : List (String × (List String × Code)) := pinnedReaderHelpers

private inductive Value where
  | symbol (name : String)
  | input (tokens : List ReaderToken)
  | bytes (data : List UInt8)
  | buffer (data : List UInt8)
  | item (value : SValue)
  | output (forms : List SValue)
  | pair (rest : List ReaderToken) (forms : List SValue)
  | atomPair (rest : List ReaderToken) (atom : SValue)
  | product (parts : List Value)
  | failed

private def asResult : Value → Option (List ReaderToken × List SValue)
  | .pair rest forms => some (rest, forms)
  | _ => none

private def resultValue : Option (List ReaderToken × List SValue) → Value
  | some (rest, forms) => .pair rest forms
  | none => .failed

private def tokenHead : ReaderToken → Value
  | .openParen => .item (.integer 40)
  | .closeParen => .item (.integer 41)
  | .openBracket => .item (.integer 91)
  | .closeBracket => .item (.integer 93)
  | .decimal _ => .item (.integer 48)
  | _ => .symbol "atom-start"

private def boolean (value : Bool) : Value := .symbol (if value then "true" else "false")

public def isSpace (b : UInt8) : Bool := b == 32 || b == 10 || b == 13 || b == 9

/-- Leaf operations on the tokenized fragment. In particular, a token
denotes a complete atom, not a request to rerun a byte recognizer. -/
private def primitive : String → List Value → Option Value
  | "fail", [] => some .failed
  -- Parse errors and their residue writes are outside this success model.
  | "simple-error", [_] | "set", [.symbol "shen.*residue*", _] => none
  | "=", [.failed, .failed] => some (boolean true)
  | "=", [_, .failed] => some (boolean false)
  | "=", [.symbol left, .symbol right] => some (boolean (left == right))
  | "=", [.item (.integer a), .item (.integer b)] => some (boolean (a == b))
  | "=", [.item (.string a), .item (.string b)] => some (boolean (a == b))
  | "=", [.product [], .product parts] => some (boolean parts.isEmpty)
  | "=", [.product [], .item (.integer _)] => some (boolean false)
  | "=", [.symbol _, .item (.integer _)] => some (boolean false)
  | "cons?", [.input tokens] => some (boolean !tokens.isEmpty)
  | "cons?", [.bytes bytes] => some (boolean !bytes.isEmpty)
  | "cons?", [.output forms] => some (boolean !forms.isEmpty)
  | "hd", [.input (token :: _)] => some (tokenHead token)
  | "hd", [.bytes (byte :: _)] | "head", [.bytes (byte :: _)] =>
    some (.item (.integer byte.toNat))
  | "hd", [.output (head :: _)] => some (.item head)
  | "hd", [.pair rest _] | "hd", [.atomPair rest _] => some (.input rest)
  | "hd", [.product (head :: _)] => some head
  | "tail", [.input (_ :: tail)] => some (.input tail)
  | "tail", [.bytes (_ :: tail)] | "tl", [.bytes (_ :: tail)] => some (.bytes tail)
  | "tl", [.product (_ :: tail)] => some (.product tail)
  | "tl", [.pair _ forms] => some (.product [.output forms])
  | "tl", [.atomPair _ atom] => some (.product [.item atom])
  | "tl", [.output (_ :: tail)] => some (.output tail)
  | "cons", [.input rest, .product [.output forms]] => some (.pair rest forms)
  | "cons", [.input rest, .product [.item atom]] => some (.atomPair rest atom)
  | "cons", [.input rest, .product [.product []]] => some (.pair rest [])
  | "cons", [.input rest, .product [.symbol "shen.skip"]] => some (.pair rest [])
  | "cons", [.bytes rest, .product [.output forms]] => some (.product [.bytes rest, .output forms])
  | "cons", [.bytes rest, .product [.product []]]
  | "cons", [.bytes rest, .product [.symbol "shen.skip"]] => some (.product [.bytes rest, .output []])
  | "cons", [.item atom, .output forms] => some (.output (atom :: forms))
  | "cons", [.output children, .output forms] => some (.output (.list children :: forms))
  | "cons", [value, .product parts] => some (.product (value :: parts))
  | "n->string", [.item (.integer n)] => some (.item (.string (String.singleton (Char.ofNat n.toNat))))
  | "cn", [.item (.string left), .item (.string right)] => some (.item (.string (left ++ right)))
  | "intern", [.item (.string text)] => some (.item (.symbol text))
  | "+", [.item (.integer a), .item (.integer b)] => some (.item (.integer (a + b)))
  | "-", [.item (.integer a), .item (.integer b)] => some (.item (.integer (a - b)))
  | "*", [.item (.integer a), .item (.integer b)] => some (.item (.integer (a * b)))
  | ">=", [.item (.integer a), .item (.integer b)] => some (boolean (a >= b))
  | ">=", [.symbol "atom-start", .item (.integer _)] => some (boolean false)
  | "<=", [.item (.integer a), .item (.integer b)] => some (boolean (a <= b))
  | "<", [.item (.integer a), .item (.integer b)] => some (boolean (a < b))
  | "string?", [.item (.string _)] => some (boolean true)
  | "shen-jit.string->bytes", [.item (.string text)] => some (.buffer text.toUTF8.data.toList)
  | "shen-jit.bytes-length", [.buffer bytes] => some (.item (.integer bytes.length))
  | "shen-jit.u8", [.buffer bytes, .item (.integer i)] =>
    if i < 0 then none else bytes[i.toNat]?.map fun byte => .item (.integer byte.toNat)
  | "shen.<sym>", [.input (.symbol name :: tail)] => some (.atomPair tail (.symbol name))
  | "shen.<number>", [.input (.decimal n :: tail)] => some (.atomPair tail (.integer n))
  | "shen.<str>", [.input (.quoted text :: tail)] => some (.atomPair tail (.string text))
  | "shen.<sym>", [.input _] | "shen.<number>", [.input _] | "shen.<str>", [.input _] => some .failed
  -- Only ordinary transport names are modeled; the special vector spelling is absent.
  | "=", [.item (.symbol _), .item (.string "<>")] => some (boolean false)
  | "=", [.symbol "$", .item (.symbol name)] => some (boolean ("$" == name))
  | "=", [.symbol "$", .item _] => some (boolean false)
  | "=", [.product [], .output forms] => some (boolean forms.isEmpty)
  | "intern", [.item (.symbol name)] => some (.item (.symbol name))
  | "shen.<singleline>", [.input _] | "shen.<multiline>", [.input _] => some .failed
  | "shen.<singleline>", [.bytes _] | "shen.<multiline>", [.bytes _] => some .failed
  | "shen-jit.skip-whitespace", [.bytes bytes] =>
    some (.bytes (bytes.dropWhile isSpace))
  | "shen.whitespace?", [.symbol _] => some (boolean false)
  | "shen.whitespace?", [.item (.integer n)] => some (boolean (n == 32 || n == 9 || n == 10 || n == 13))
  -- The byte lane contains lowercase ASCII, digits and transport delimiters.
  | "shen.uppercase?", [.item (.integer n)] => some (boolean (65 ≤ n && n ≤ 90))
  | "shen.misc?", [.item (.integer _)] => some (boolean false)
  | "shen.<str>", [.bytes _] => some .failed
  | _, _ => none

private inductive Evaluation where
  | done (value : Option Value)
  | request (input : List ReaderToken) (next : Value → Evaluation)
  | byteRequest (input : List UInt8) (next : Value → Evaluation)
  | atomRequest (input : List UInt8) (next : Value → Evaluation)
  | compileRequest (input : List UInt8) (next : Value → Evaluation)
  | bufferRequest (buffer : List UInt8) (index : Int) (acc : List UInt8) (next : Value → Evaluation)
  | bufferRead (buffer : List UInt8) (index : Int) (next : Value → Evaluation)
  | stringBytesRequest (source : String) (next : Value → Evaluation)

private def evaluate (call : String → List Value → (Value → Evaluation) → Evaluation) :
    Code → List (String × Value) → (Value → Evaluation) → Evaluation
  | tree, env, yield =>
    match tree with
    | .atom name => yield ((env.lookup name).getD (.symbol name))
    | .integer n => yield (.item (.integer n))
    | .text text => yield (.item (.string text))
    | .empty => yield (.product [])
    | .bind name rhs body =>
      evaluate call rhs env fun value => evaluate call body ((name, value) :: env) yield
    | .branch test yes no =>
      evaluate call test env fun
        | .symbol "true" => evaluate call yes env yield
        | .symbol "false" => evaluate call no env yield
        | _ => .done none
    | .call0 name => call name [] yield
    | .call1 name arg =>
      evaluate call arg env fun value => call name [value] yield
    | .call2 name arg arg₂ =>
      evaluate call arg env fun value =>
        evaluate call arg₂ env fun value₂ => call name [value, value₂] yield
    | .call3 name first second third =>
      evaluate call first env fun a =>
        evaluate call second env fun b =>
          evaluate call third env fun c => call name [a, b, c] yield
    | .apply1 fn arg =>
      evaluate call fn env fun
        | .symbol name => evaluate call arg env fun value => call name [value] yield
        | _ => .done none
    | .sequence first second =>
      evaluate call first env fun _ => evaluate call second env yield
    | .trapSuccess body =>
      match evaluate call body env (fun value => .done (some value)) with
      | .done (some value) => yield value
      | _ => .done none

private def invokeWith (suspendAtoms : Bool) : Nat → String → List Value → (Value → Evaluation) → Evaluation
  | 0, _, _, _ => .done none
  | fuel + 1, name, args, yield =>
    if name == "shen.<s-exprs>" then
      match args with
      | [.input input] => .request input yield
      | [.bytes input] => .byteRequest input yield
      | _ => .done none
    else if suspendAtoms && name == "shen.<atom>" then
      match args with
      | [.bytes input] => .atomRequest input yield
      | _ => .done none
    else
      let body := match name, args with
        | "shen.<sym>", [.input _] | "shen.<number>", [.input _] => none
        | _, _ => helperBodies.lookup name
      match body with
      | some (params, body) =>
        if params.length == args.length then evaluate (invokeWith suspendAtoms fuel) body (params.zip args) yield
        else .done none
      | none =>
        match primitive name args with
        | some value => yield value
        | none => .done none

private abbrev invoke := invokeWith false

private def byteAtomResult (bytes : List UInt8) : Option Value :=
  match invoke 32 "shen.<atom>" [.bytes bytes] (fun result => .done (some result)) with
  | .done value => value
  | _ => none

public def recognizeByteAtom (bytes : List UInt8) : Option (List UInt8 × ReaderToken) :=
  match byteAtomResult bytes with
  | some (.product [.bytes rest, .item (.symbol name)]) => some (rest, .symbol name)
  | some (.product [.bytes rest, .item (.integer n)]) => some (rest, .decimal n)
  | _ => none

set_option maxRecDepth 4096 in
example : recognizeByteAtom [106, 111, 32] = some ([32], .symbol "jo") := by rfl
set_option maxRecDepth 4096 in
example : recognizeByteAtom [49, 50, 55, 41] = some ([41], .decimal 127) := by rfl

private def tags : List String := ["jb", "ja", "ji", "jo", "jnull", "jtrue", "jfalse"]

private def decimalBytes (n : Nat) : List UInt8 :=
  let digit (k : Nat) := UInt8.ofNat (48 + k % 10)
  let units := [digit n]
  let tens := if n < 10 then units else digit (n / 10) :: units
  if n < 100 then tens else digit (n / 100) :: tens

/-- Canonical spellings in the pinned transport alphabet. -/
public def atomSpelling : ReaderToken → Option (List UInt8)
  | .symbol name => some name.toUTF8.data.toList
  | .decimal n => if 0 ≤ n && n < 256 then some (decimalBytes n.toNat) else none
  | _ => none

private def leafMatches (tail : List UInt8) (token : ReaderToken) : Bool :=
  match atomSpelling token with
  | none => true
  | some spelling =>
    [32, 41].all fun boundary =>
      recognizeByteAtom (spelling ++ boundary :: tail) == some (boundary :: tail, token)

private theorem leafMatches_of_results {tail : List UInt8} {token : ReaderToken}
    (spelling : List UInt8) (canonical : atomSpelling token = some spelling)
    (space : recognizeByteAtom (spelling ++ 32 :: tail) = some (32 :: tail, token))
    (close : recognizeByteAtom (spelling ++ 41 :: tail) = some (41 :: tail, token)) :
    leafMatches tail token = true := by
  simp [leafMatches, canonical, space, close]

-- The domain check below verifies that this finite test basis covers
-- every decimal leaf of the exact request.
private def requestNumerals : List Int :=
  [32, 40, 41, 45, 46, 47, 48, 49, 50, 52, 53, 54, 58, 61, 64, 69, 73, 75, 80, 83,
    84, 88, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111,
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121]

private def transportLeaf (token : ReaderToken) : Bool :=
  match token with
  | .symbol name => tags.contains name
  | .decimal n => requestNumerals.contains n
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
private theorem exact_leaf_domain :
    (emitReaderTokens requestForm []).all transportLeaf = true := by cbv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
private theorem leaf_matches_of_transport (tail : List UInt8) (token : ReaderToken)
    (valid : transportLeaf token = true) : leafMatches tail token = true := by
  cases token with
  | symbol name =>
    have checked : tags.all (fun s => leafMatches tail (.symbol s)) = true := by
      simp only [tags, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' first | exact True.intro | apply And.intro
      all_goals exact leafMatches_of_results _ rfl rfl rfl
    exact List.all_eq_true.mp checked name (List.contains_iff_mem.mp valid)
  | decimal n =>
    have checked : requestNumerals.all (fun k => leafMatches tail (.decimal k)) = true := by
      simp only [requestNumerals, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' first | exact True.intro | apply And.intro
      all_goals exact leafMatches_of_results _ rfl rfl rfl
    exact List.all_eq_true.mp checked n (List.contains_iff_mem.mp valid)
  | _ => rfl

/-- Every atom in the exact request is recognized by the generated byte
grammar on its canonical transport spelling, leaving the full suffix unread. -/
public theorem exact_request_leaf_recognized {token : ReaderToken} {spelling : List UInt8}
    {boundary : UInt8} (tail : List UInt8) (member : token ∈ emitReaderTokens requestForm [])
    (canonical : atomSpelling token = some spelling) (separator : boundary ∈ ([32, 41] : List UInt8)) :
    recognizeByteAtom (spelling ++ boundary :: tail) = some (boundary :: tail, token) := by
  have checked := leaf_matches_of_transport tail token (List.all_eq_true.mp exact_leaf_domain token member)
  unfold leafMatches at checked
  rw [canonical] at checked
  have accepted : ([32, 41] : List UInt8).all (fun byte =>
      recognizeByteAtom (spelling ++ byte :: tail) == some (byte :: tail, token)) = true :=
    checked
  exact beq_iff_eq.mp (List.all_eq_true.mp accepted boundary separator)

/-- A byte-to-token execution trace. The atom constructor invokes the
generated recognizer on the entire remaining byte stream. -/
public def atomStarts : List UInt8 := [106, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]

public inductive RecognizesRequest : List UInt8 → List ReaderToken → Prop where
  | nil : RecognizesRequest [] []
  | space : (bytes.head?.any isSpace = false) →
      RecognizesRequest bytes tokens → RecognizesRequest (32 :: bytes) tokens
  | openParen : RecognizesRequest bytes tokens →
      RecognizesRequest (40 :: bytes) (.openParen :: tokens)
  | closeParen : RecognizesRequest bytes tokens →
      RecognizesRequest (41 :: bytes) (.closeParen :: tokens)
  | atom : head ∈ atomStarts → recognizeByteAtom (head :: input) = some (rest, token) →
      RecognizesRequest rest tokens → RecognizesRequest (head :: input) (token :: tokens)

private def afterToken (tokens : List ReaderToken) (bytes : List UInt8) : List UInt8 :=
  match tokens with
  | [] | .closeParen :: _ => bytes
  | _ => 32 :: bytes

-- The final close is kept separate, so every preceding atom has a separator.
private def renderRequestPrefix : List ReaderToken → List UInt8
  | [] => [41]
  | token :: rest =>
    let bytes := renderRequestPrefix rest
    match token with
    | .openParen => 40 :: bytes
    | .closeParen => 41 :: afterToken rest bytes
    | _ => (atomSpelling token).getD [] ++ afterToken rest bytes

private theorem afterToken_recognized {tokens : List ReaderToken} {bytes : List UInt8}
    (clean : bytes.head?.any isSpace = false)
    (run : RecognizesRequest bytes (tokens ++ [.closeParen])) :
    RecognizesRequest (afterToken tokens bytes) (tokens ++ [.closeParen]) := by
  cases tokens with
  | nil => exact run
  | cons token rest => cases token <;> first | exact run | exact .space clean run

private theorem renderRequestPrefix_recognized (leading : List ReaderToken)
    (members : ∀ token ∈ leading, token ∈ emitReaderTokens requestForm [])
    (supported : ∀ token ∈ leading, token = .openParen ∨ token = .closeParen ∨
      ∃ head tail, atomSpelling token = some (head :: tail) ∧ head ∈ atomStarts) :
    RecognizesRequest (renderRequestPrefix leading) (leading ++ [.closeParen]) := by
  induction leading with
  | nil => exact .closeParen .nil
  | cons token rest ih =>
    have tail := ih (fun t h => members t (List.mem_cons_of_mem _ h))
      (fun t h => supported t (List.mem_cons_of_mem _ h))
    have clean : (renderRequestPrefix rest).head?.any isSpace = false := by
      cases rest with
      | nil => rfl
      | cons t ts =>
        rcases supported t (List.mem_cons_of_mem _ List.mem_cons_self) with
          rfl | rfl | ⟨b, spelling, h, start⟩
        · rfl
        · rfl
        · cases t with
          | symbol | decimal =>
            simp only [renderRequestPrefix, h, Option.getD_some, List.cons_append,
              List.head?_cons, Option.any_some]
            simp only [atomStarts, List.mem_cons, List.not_mem_nil, or_false] at start
            rcases start with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          | _ => cases h
    have suffix := afterToken_recognized clean tail
    rcases supported token List.mem_cons_self with rfl | rfl | ⟨head, spelling, h, start⟩
    · exact .openParen tail
    · exact .closeParen suffix
    · have firstByte : ∃ b bytes, b ∈ ([32, 41] : List UInt8) ∧
          afterToken rest (renderRequestPrefix rest) = b :: bytes := by
        cases rest with
        | nil => exact ⟨41, [], by decide, rfl⟩
        | cons hd tl =>
          cases hd <;> first
          | exact ⟨32, _, List.mem_cons_self, rfl⟩
          | exact ⟨41, _, by decide, rfl⟩
      obtain ⟨b, bytes, separator, remainder⟩ := firstByte
      have leaf := exact_request_leaf_recognized bytes (members token List.mem_cons_self) h separator
      have evaluated : recognizeByteAtom
          ((head :: spelling) ++ afterToken rest (renderRequestPrefix rest)) =
          some (afterToken rest (renderRequestPrefix rest), token) := by
        rw [remainder]
        exact leaf
      cases token with
      | symbol | decimal =>
        simp only [renderRequestPrefix, h, Option.getD_some]
        exact .atom start evaluated suffix
      | _ => cases h

private noncomputable def requestPrefix := (emitReaderTokens requestForm []).dropLast

section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000

private theorem requestPrefix_tokens :
    requestPrefix ++ [.closeParen] = emitReaderTokens requestForm [] := by
  apply beq_iff_eq.mp
  cbv

private theorem render_exact_request :
    renderRequestPrefix requestPrefix = parenthesizedRequestBytes.data.toList := by
  change renderRequestPrefix requestPrefix = parenthesizedRequestChunks.flatten
  apply beq_iff_eq.mp
  cbv

private def supportedToken (token : ReaderToken) : Bool :=
  token == .openParen || token == .closeParen ||
    ((atomSpelling token).bind List.head?).any atomStarts.contains

private theorem requestPrefix_supported : requestPrefix.all supportedToken = true := by cbv
end

/-- The original parenthesized byte stream has a recognition trace using
the pinned KLambda atom recognizer at every atom, including its full suffix. -/
public theorem exact_request_recognition :
    RecognizesRequest parenthesizedRequestBytes.data.toList (emitReaderTokens requestForm []) := by
  rw [← render_exact_request, ← requestPrefix_tokens]
  apply renderRequestPrefix_recognized
  · intro token member
    rw [← requestPrefix_tokens]
    exact List.mem_append_left _ member
  · intro token member
    have h := List.all_eq_true.mp requestPrefix_supported token member
    simp only [supportedToken, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (opened | closed) | atom
    · exact Or.inl opened
    · exact Or.inr (Or.inl closed)
    · cases hs : atomSpelling token with
      | none => simp [hs] at atom
      | some spelling =>
        cases spelling with
        | nil => simp [hs] at atom
        | cons head tail =>
          exact Or.inr (Or.inr ⟨head, tail, rfl, by simpa [hs] using atom⟩)

private def resume (recur : List ReaderToken → Option (List ReaderToken × List SValue)) :
    Nat → Evaluation → Option (List ReaderToken × List SValue)
  | _, .done value => value.bind asResult
  | fuel + 1, .request input next => resume recur fuel (next (resultValue (recur input)))
  | 0, .request .. => none
  | _, .byteRequest .. | _, .atomRequest .. | _, .compileRequest .. => none
  | _, .bufferRequest .. | _, .bufferRead .. => none
  | _, .stringBytesRequest .. => none

private def beginBranch (input : List ReaderToken) :=
  evaluate (invoke 8) sequenceBody [("V2680", .input input)] (fun value => .done (some value))

private def runBranch (recur : List ReaderToken → Option (List ReaderToken × List SValue))
    (input : List ReaderToken) : Option (List ReaderToken × List SValue) :=
  resume recur 2 (beginBranch input)

private def beginByteBranch (input : List UInt8) :=
  evaluate (invokeWith true 8) sequenceBody [("V2680", .bytes input)] (fun value => .done (some value))

private def bytePair (rest : List UInt8) (forms : List SValue) : Value :=
  .product [.bytes rest, .output forms]

private def beginCompile (input : List UInt8) : Evaluation :=
  evaluate (invoke 8) compileBody [("V112", .symbol "shen.<s-exprs>"), ("V113", .bytes input)]
    (fun value => .done (some value))

private def conversionCall (name : String) (args : List Value) (yield : Value → Evaluation) :
    Evaluation :=
  match name, args with
  | "shen-jit.buffer->list", [.buffer buffer, .item (.integer index), .product []] =>
    .bufferRequest buffer index [] yield
  | "shen-jit.buffer->list", [.buffer buffer, .item (.integer index), .bytes acc] =>
    .bufferRequest buffer index acc yield
  | "cons", [.item (.integer byte), .bytes acc] =>
    yield (.bytes (UInt8.ofNat byte.toNat :: acc))
  | "shen-jit.u8", [.buffer buffer, .item (.integer index)] =>
    .bufferRead buffer index yield
  | _, _ =>
    match primitive name args with
    | some value => yield value
    | none => .done none

private def beginBufferList (buffer : List UInt8) (index : Int) (acc : List UInt8) :=
  evaluate conversionCall bufferListBody
    [("Buffer", .buffer buffer), ("I", .item (.integer index)), ("Acc", .bytes acc)]
    (fun value => .done (some value))

private inductive BufferListRun (buffer : List UInt8) : Int → List UInt8 → List UInt8 → Prop where
  | done : beginBufferList buffer index acc = .done (some (.bytes result)) →
      BufferListRun buffer index acc result
  | step : beginBufferList buffer index acc = .bufferRead buffer index readNext →
      primitive "shen-jit.u8" [.buffer buffer, .item (.integer index)] = some byte →
      readNext byte = .bufferRequest buffer nextIndex nextAcc next →
      BufferListRun buffer nextIndex nextAcc result →
      next (.bytes result) = .done (some (.bytes result)) →
      BufferListRun buffer index acc result

set_option maxRecDepth 4096 in
private theorem bufferList_negative (buffer acc : List UInt8) :
    BufferListRun buffer (-1) acc acc :=
  .done rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem bufferList_step (buffer acc : List UInt8) (index : Nat) (byte : UInt8)
    (get : buffer[index]? = some byte)
    (tail : BufferListRun buffer (Int.ofNat index - 1) (byte :: acc) result) :
    BufferListRun buffer (Int.ofNat index) acc result := by
  refine BufferListRun.step (byte := .item (.integer byte.toNat))
    (readNext := match beginBufferList buffer (Int.ofNat index) acc with
      | .bufferRead _ _ next => next
      | _ => fun _ => .done none)
    (next := fun value => .done (some value)) ?_ ?_ ?_ tail rfl
  · rfl
  · change buffer[index]?.map (fun b => Value.item (.integer b.toNat)) = _
    rw [get]
    rfl
  · change Evaluation.bufferRequest buffer (Int.ofNat index - 1)
      (UInt8.ofNat byte.toNat :: acc) _ = _
    rw [UInt8.ofNat_toNat]

private theorem bufferList_prefix (prefixBytes suffix acc : List UInt8) :
    BufferListRun (prefixBytes ++ suffix) (Int.ofNat prefixBytes.length - 1) acc
      (prefixBytes ++ acc) := by
  induction h : prefixBytes.reverse generalizing prefixBytes suffix acc with
  | nil =>
    have eq := congrArg List.reverse h
    simp at eq
    subst prefixBytes
    exact bufferList_negative _ _
  | cons byte reversed ih =>
    have eq := congrArg List.reverse h
    simp at eq
    subst prefixBytes
    let prefixBytes := reversed.reverse
    have get : ((prefixBytes ++ [byte]) ++ suffix)[prefixBytes.length]? = some byte := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have tail := ih prefixBytes (byte :: suffix) (byte :: acc) (by simp [prefixBytes])
    simp only [List.append_assoc, List.singleton_append] at tail get ⊢
    have indexEq : (Int.ofNat (prefixBytes.length + 1) - 1) = Int.ofNat prefixBytes.length := by
      change ((prefixBytes.length : Int) + 1) - 1 = (prefixBytes.length : Int)
      omega
    rw [List.length_append, List.length_singleton, indexEq]
    exact bufferList_step _ _ _ _ get tail

private theorem bufferList_full (buffer : List UInt8) :
    BufferListRun buffer (Int.ofNat buffer.length - 1) [] buffer := by
  simpa using bufferList_prefix buffer [] []

private def beginStringBytes (source : String) : Evaluation :=
  evaluate conversionCall stringBytesBody [("S", .item (.string source))]
    (fun value => .done (some value))

private def StringBytesRun (source : String) (bytes : List UInt8) : Prop :=
  ∃ buffer index acc next, beginStringBytes source = .bufferRequest buffer index acc next ∧
    BufferListRun buffer index acc bytes ∧ next (.bytes bytes) = .done (some (.bytes bytes))

set_option maxRecDepth 4096 in
private theorem stringBytes_utf8 (source : String) :
    StringBytesRun source source.toUTF8.data.toList :=
  ⟨_, _, [], _, rfl, bufferList_full _, rfl⟩

private def beginUnprocessed (source : String) : Evaluation :=
  evaluate (fun name args yield =>
    match name, args with
    | "shen.str->bytes", [.item (.string text)] => .stringBytesRequest text yield
    | "compile", [.symbol "shen.<s-exprs>", .bytes input] => .compileRequest input yield
    | _, _ => .done none)
    unprocessedBody [("V2600", .item (.string source))] (fun value => .done (some value))

/-- Evaluate the generated wrapper around one parser call. The callback
supplies the parser's checked YACC pair, or `fail` for a failed parse. -/
private def resumeCompile (parse : List UInt8 → Option (List UInt8 × List SValue))
    (input : List UInt8) : Option (List SValue) :=
  match beginCompile input with
  | .byteRequest bytes next =>
    let parsed := match parse bytes with
      | some (rest, forms) => bytePair rest forms
      | none => .failed
    match next parsed with
    | .done (some (.output forms)) => some forms
    | _ => none
  | _ => none

set_option maxRecDepth 4096 in
private theorem resumeCompile_eq (parse : List UInt8 → Option (List UInt8 × List SValue))
    (input : List UInt8) : resumeCompile parse input = finishRequestParse (parse input) := by
  change (match (match beginCompile input with
    | .byteRequest _ next => next
    | _ => fun _ => .done none) (match parse input with
      | some (rest, forms) => bytePair rest forms
      | none => .failed) with
    | .done (some (.output forms)) => some forms
    | _ => none) = _
  cases h : parse input with
  | none => rfl
  | some result =>
    obtain ⟨rest, forms⟩ := result
    cases rest <;> rfl

-- Successful executions of the suspended evaluator. Recursive calls receive
-- the byte suffix produced by the generated helper, without re-tokenizing.
mutual
  private inductive ByteSequenceRun : List UInt8 → List UInt8 → List SValue → Prop where
    | run : ResumesByteSequence (beginByteBranch input) rest forms →
        ByteSequenceRun input rest forms

  private inductive ResumesByteSequence : Evaluation → List UInt8 → List SValue → Prop where
    | done : ResumesByteSequence (.done (some (bytePair rest forms))) rest forms
    | recur : ByteSequenceRun input suffix output →
        ResumesByteSequence (next (bytePair suffix output)) rest forms →
        ResumesByteSequence (.byteRequest input next) rest forms
    | atom : byteAtomResult input = some value →
        ResumesByteSequence (next value) rest forms →
        ResumesByteSequence (.atomRequest input next) rest forms
end

public def RunsByteSequence (input rest : List UInt8) (forms : List SValue) : Prop :=
  ByteSequenceRun input rest forms

/-- Successful execution of the pinned `compile` body with the byte
sequence parser as its grammar argument. -/
public def RunsByteCompile (input : List UInt8) (forms : List SValue) : Prop :=
  ∃ next rest parsed, beginCompile input = .byteRequest input next ∧
    RunsByteSequence input rest parsed ∧ next (bytePair rest parsed) = .done (some (.output forms))

/-- Successful execution of the generated unprocessed reader, with the
string conversion specified by its UTF-8 bytes. -/
public def RunsUnprocessedReader (source : String) (forms : List SValue) : Prop :=
  ∃ bytes convertNext compileNext,
    beginUnprocessed source = .stringBytesRequest source convertNext ∧
    StringBytesRun source bytes ∧
    convertNext (.bytes bytes) = .compileRequest bytes compileNext ∧
    RunsByteCompile bytes forms ∧
    compileNext (.output forms) = .done (some (.output forms))

set_option maxRecDepth 4096 in
private theorem compile_of_empty_remainder {input : List UInt8} {forms : List SValue}
    (parsed : RunsByteSequence input [] forms) : RunsByteCompile input forms := by
  exact ⟨_, [], forms, rfl, parsed, rfl⟩

private theorem byteAtomResult_symbol {input rest : List UInt8} {name : String}
    (h : recognizeByteAtom input = some (rest, .symbol name)) :
    byteAtomResult input = some (.product [.bytes rest, .item (.symbol name)]) := by
  unfold recognizeByteAtom at h
  split at h <;> cases h <;> assumption

private theorem byteAtomResult_decimal {input rest : List UInt8} {n : Int}
    (h : recognizeByteAtom input = some (rest, .decimal n)) :
    byteAtomResult input = some (.product [.bytes rest, .item (.integer n)]) := by
  unfold recognizeByteAtom at h
  split at h <;> cases h <;> assumption

private def runSequenceCore : Nat → List ReaderToken → Option (List ReaderToken × List SValue)
  | 0, _ => none
  | fuel + 1, input => runBranch (runSequenceCore fuel) input

/-- The generated dispatcher with its atom results checked against the
byte-level recognizers on the transport spellings. -/
public def runSequence (fuel : Nat) (input : List ReaderToken) :
    Option (List ReaderToken × List SValue) :=
  if input.all (leafMatches []) then runSequenceCore fuel input else none

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem branch_nil (recur : List ReaderToken → Option (List ReaderToken × List SValue)) :
    runBranch recur [] = some ([], []) := by rfl

private theorem branch_close (recur : List ReaderToken → Option (List ReaderToken × List SValue))
    (tail : List ReaderToken) :
    runBranch recur (.closeParen :: tail) = some (.closeParen :: tail, []) := by rfl

private theorem branch_symbol {recur : List ReaderToken → Option (List ReaderToken × List SValue)}
    {tail rest : List ReaderToken} {forms : List SValue} (name : String)
    (next : recur tail = some (rest, forms)) :
    runBranch recur (.symbol name :: tail) = some (rest, .symbol name :: forms) := by
  change resume recur 2 (.request tail _) = _
  simp only [resume, next]
  rfl

private theorem branch_decimal {recur : List ReaderToken → Option (List ReaderToken × List SValue)}
    {tail rest : List ReaderToken} {forms : List SValue} (n : Int)
    (next : recur tail = some (rest, forms)) :
    runBranch recur (.decimal n :: tail) = some (rest, .integer n :: forms) := by
  change resume recur 2 (.request tail _) = _
  simp only [resume, next]
  rfl

private theorem branch_quoted {recur : List ReaderToken → Option (List ReaderToken × List SValue)}
    {tail rest : List ReaderToken} {forms : List SValue} (text : String)
    (next : recur tail = some (rest, forms)) :
    runBranch recur (.quoted text :: tail) = some (rest, .string text :: forms) := by
  change resume recur 2 (.request tail _) = _
  simp only [resume, next]
  rfl

private def spliceGuard (children forms : List SValue) (yield : Value → Evaluation) : Evaluation :=
  match helperBodies.lookup "shen.add-sexpr" with
  | some (params, .branch test _ _) =>
    evaluate (invoke 7) test (params.zip [.output children, .output forms]) yield
  | _ => .done none

-- The source guard still recognizes the special two-element splice spelling.
example : spliceGuard [.symbol "$", .string "a"] [] (fun value => .done (some value)) =
    .done (some (.symbol "true")) := rfl

private theorem spliceGuard_false (children forms : List SValue) (yield : Value → Evaluation)
    (ordinary : children.head? ≠ some (.symbol "$")) :
    spliceGuard children forms yield = yield (.symbol "false") := by
  cases children with
  | nil => rfl
  | cons head tail =>
    cases head with
    | integer | string | list => rfl
    | symbol name =>
      have notDollar : ("$" == name) = false := by
        apply Bool.eq_false_iff.mpr
        intro equal
        have same := beq_iff_eq.mp equal
        subst name
        exact ordinary rfl
      cases tail with
      | nil =>
        change (match boolean ("$" == name) with
          | .symbol "true" | .symbol "false" => yield (.symbol "false")
          | _ => Evaluation.done none) = _
        rw [notDollar]
        rfl
      | cons term tail =>
        change (match boolean ("$" == name) with
          | .symbol "true" => yield (boolean tail.isEmpty)
          | .symbol "false" => yield (.symbol "false")
          | _ => Evaluation.done none) = _
        rw [notDollar]
        rfl

private def finishAddSexpr (children forms : List SValue) (yield : Value → Evaluation) :
    Value → Evaluation :=
  match helperBodies.lookup "shen.add-sexpr" with
  | some (params, .branch _ yes no) =>
    let env := params.zip [.output children, .output forms]
    fun
    | .symbol "true" => evaluate (invoke 7) yes env yield
    | .symbol "false" => evaluate (invoke 7) no env yield
    | _ => .done none
  | _ => fun _ => .done none

private theorem addSexpr_ordinary (children forms : List SValue) (yield : Value → Evaluation)
    (ordinary : children.head? ≠ some (.symbol "$")) :
    invoke 8 "shen.add-sexpr" [.output children, .output forms] yield =
      yield (.output (.list children :: forms)) := by
  change spliceGuard children forms (finishAddSexpr children forms yield) = _
  rw [spliceGuard_false children forms _ ordinary]
  rfl

private theorem branch_paren {recur : List ReaderToken → Option (List ReaderToken × List SValue)}
    {tail after rest : List ReaderToken} {children forms : List SValue}
    (inside : recur tail = some (.closeParen :: after, children))
    (next : recur after = some (rest, forms))
    (ordinary : children.head? ≠ some (.symbol "$")) :
    runBranch recur (.openParen :: tail) = some (rest, .list children :: forms) := by
  change resume recur 2 (.request tail _) = _
  simp only [resume, inside]
  change resume recur 1 (.request after _) = _
  simp only [resume, next]
  change resume recur 0 (invoke 8 "shen.add-sexpr" [.output children, .output forms] _) = _
  rw [addSexpr_ordinary children forms _ ordinary]
  rfl

private theorem byte_nil : RunsByteSequence [] [] [] := by
  apply ByteSequenceRun.run
  exact .atom rfl .done

private theorem byte_close (tail : List UInt8) : RunsByteSequence (41 :: tail) (41 :: tail) [] := by
  apply ByteSequenceRun.run
  exact .atom rfl .done

private theorem byte_open {input after rest : List UInt8} {children forms : List SValue}
    (inside : RunsByteSequence input (41 :: after) children)
    (next : RunsByteSequence after rest forms)
    (ordinary : children.head? ≠ some (.symbol "$")) :
    RunsByteSequence (40 :: input) rest (.list children :: forms) := by
  apply ByteSequenceRun.run
  change ResumesByteSequence (.byteRequest input _) _ _
  apply ResumesByteSequence.recur inside
  change ResumesByteSequence (.byteRequest after _) _ _
  apply ResumesByteSequence.recur next
  change ResumesByteSequence (invoke 8 "shen.add-sexpr" [.output children, .output forms] _) _ _
  rw [addSexpr_ordinary children forms _ ordinary]
  exact .done

private theorem byte_atom {head : UInt8} {input suffix rest : List UInt8} {forms : List SValue}
    (start : head ∈ atomStarts) (value : SValue)
    (recognized : byteAtomResult (head :: input) = some (.product [.bytes suffix, .item value]))
    (next : RunsByteSequence suffix rest forms) :
    RunsByteSequence (head :: input) rest (value :: forms) := by
  simp only [atomStarts, List.mem_cons, List.not_mem_nil, or_false] at start
  rcases start with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply ByteSequenceRun.run <;>
    exact .atom recognized (.recur next .done)

private theorem skip_clean (bytes : List UInt8) (clean : bytes.head?.any isSpace = false) :
    bytes.dropWhile isSpace = bytes := by
  cases bytes with
  | nil => rfl
  | cons head tail =>
    change isSpace head = false at clean
    simp [List.dropWhile, clean]

private theorem byte_space {input rest : List UInt8} {forms : List SValue}
    (clean : input.head?.any isSpace = false) (next : RunsByteSequence input rest forms) :
    RunsByteSequence (32 :: input) rest forms := by
  apply ByteSequenceRun.run
  apply ResumesByteSequence.atom (show byteAtomResult (32 :: input) = some .failed from rfl)
  change ResumesByteSequence (.byteRequest (input.dropWhile isSpace) _) _ _
  rw [skip_clean input clean]
  exact .recur next .done

end

private theorem sequence_refines (fuel : Nat) (input rest : List ReaderToken)
    (forms : List SValue) (parsed : parseRequestSequence fuel input = some (rest, forms))
    (ordinary : ReaderToken.symbol "$" ∉ input) :
    runSequenceCore fuel input = some (rest, forms) ∧ ReaderToken.symbol "$" ∉ rest ∧
      SValue.symbol "$" ∉ forms := by
  induction fuel generalizing input rest forms with
  | zero => cases parsed
  | succ fuel ih =>
    cases input with
    | nil =>
      cases parsed
      exact ⟨branch_nil _, by simp, by simp⟩
    | cons head tail =>
      have tailOrdinary : ReaderToken.symbol "$" ∉ tail :=
        fun member => ordinary (List.mem_cons_of_mem _ member)
      have atomStep (value : SValue) (notDollar : SValue.symbol "$" ≠ value)
          (branch : ∀ {r : List ReaderToken} {vs : List SValue},
            runSequenceCore fuel tail = some (r, vs) →
            runBranch (runSequenceCore fuel) (head :: tail) = some (r, value :: vs))
          (result : (parseRequestSequence fuel tail).bind
            (fun pair => some (pair.1, value :: pair.2)) = some (rest, forms)) :
          runSequenceCore (fuel + 1) (head :: tail) = some (rest, forms) ∧
            ReaderToken.symbol "$" ∉ rest ∧ SValue.symbol "$" ∉ forms := by
        cases h : parseRequestSequence fuel tail with
        | none => simp [h] at result
        | some pair =>
          obtain ⟨r, vs⟩ := pair
          rw [h, Option.bind_some] at result
          cases result
          obtain ⟨run, safeRest, safeForms⟩ := ih tail r vs h tailOrdinary
          exact ⟨branch run, safeRest, by simpa [notDollar] using safeForms⟩
      cases head with
      | symbol name =>
        apply atomStep (.symbol name) _ (branch_symbol name) parsed
        intro same
        cases same
        exact ordinary List.mem_cons_self
      | decimal n => exact atomStep (.integer n) (by simp) (branch_decimal n) parsed
      | quoted text => exact atomStep (.string text) (by simp) (branch_quoted text) parsed
      | closeParen =>
        cases parsed
        exact ⟨branch_close _ _, ordinary, by simp⟩
      | openBracket | closeBracket => cases parsed
      | openParen =>
        simp only [parseRequestSequenceWith, id] at parsed
        cases h : parseRequestSequenceWith id fuel tail with
        | none => rw [h] at parsed; cases parsed
        | some pair =>
          obtain ⟨residue, children⟩ := pair
          cases residue with
          | nil => rw [h] at parsed; cases parsed
          | cons close after =>
            rw [h] at parsed
            change (if close == ReaderToken.closeParen then
              (parseRequestSequence fuel after).bind
                (fun next => some (next.1, SValue.list children :: next.2))
              else none) = _ at parsed
            by_cases hc : close = .closeParen
            · subst close
              cases hnext : parseRequestSequence fuel after with
              | none => simp [hnext] at parsed
              | some next =>
                obtain ⟨r, vs⟩ := next
                simp only [beq_self_eq_true, ↓reduceIte, hnext, Option.bind_some] at parsed
                obtain ⟨inside, safeAfter, safeChildren⟩ := ih tail _ _ h tailOrdinary
                obtain ⟨next, safeRest, safeForms⟩ := ih after r vs hnext
                  (fun member => safeAfter (List.mem_cons_of_mem _ member))
                have guard : children.head? ≠ some (.symbol "$") := by
                  cases children with
                  | nil => simp
                  | cons head tail =>
                    intro same
                    cases same
                    exact safeChildren List.mem_cons_self
                cases parsed
                exact ⟨branch_paren inside next guard, safeRest, by simpa using safeForms⟩
            · simp [hc] at parsed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
/-- The exact wire never supplies the splice marker to a parenthesis action. -/
private theorem exact_request_no_splices :
    ReaderToken.symbol "$" ∉ emitReaderTokens requestForm [] := by
  have check : (emitReaderTokens requestForm []).contains (.symbol "$") = false := by cbv
  simpa using check

private def ByteRemainder (bytes : List UInt8) (tokens : List ReaderToken) : Prop :=
  RecognizesRequest bytes tokens ∧
    (tokens = [] → bytes = []) ∧
    (∀ after, tokens = .closeParen :: after →
      ∃ suffix, bytes = 41 :: suffix ∧ RecognizesRequest suffix after)

private theorem byte_sequence_refines (fuel : Nat) {input : List UInt8}
    {tokens rest : List ReaderToken} {forms : List SValue}
    (trace : RecognizesRequest input tokens)
    (parsed : parseRequestSequence fuel tokens = some (rest, forms))
    (ordinary : ReaderToken.symbol "$" ∉ tokens) :
    ∃ remaining, RunsByteSequence input remaining forms ∧ ByteRemainder remaining rest := by
  induction fuel generalizing input tokens rest forms with
  | zero => cases parsed
  | succ fuel ih =>
    induction trace with
    | nil => cases parsed; exact ⟨[], byte_nil, .nil, fun _ => rfl, by simp⟩
    | space clean _ inner =>
      obtain ⟨remaining, run, stopped⟩ := inner parsed ordinary
      exact ⟨remaining, byte_space clean run, stopped⟩
    | closeParen trace =>
      cases parsed
      refine ⟨_, byte_close _, .closeParen trace, by simp, ?_⟩
      intro after same
      cases same
      exact ⟨_, rfl, trace⟩
    | @openParen input tokens trace _ =>
      simp only [parseRequestSequenceWith, id] at parsed
      cases h : parseRequestSequenceWith id fuel tokens with
      | none => rw [h] at parsed; cases parsed
      | some pair =>
        obtain ⟨residue, children⟩ := pair
        cases residue with
        | nil => rw [h] at parsed; cases parsed
        | cons close after =>
          rw [h] at parsed
          change (if close == ReaderToken.closeParen then
            (parseRequestSequence fuel after).bind
              (fun next => some (next.1, SValue.list children :: next.2))
            else none) = _ at parsed
          by_cases hc : close = .closeParen
          · subst close
            have safe : ReaderToken.symbol "$" ∉ tokens :=
              fun member => ordinary (List.mem_cons_of_mem _ member)
            obtain ⟨_, inside, _, _, atClose⟩ := ih trace h safe
            obtain ⟨suffix, rfl, suffixTrace⟩ := atClose after rfl
            obtain ⟨_, safeAfter, safeChildren⟩ := sequence_refines fuel _ _ _ h safe
            cases hnext : parseRequestSequence fuel after with
            | none => simp [hnext] at parsed
            | some next =>
              obtain ⟨r, vs⟩ := next
              simp only [beq_self_eq_true, ↓reduceIte, hnext, Option.bind_some] at parsed
              obtain ⟨remaining, next, stopped⟩ := ih suffixTrace hnext
                (fun member => safeAfter (List.mem_cons_of_mem _ member))
              have guard : children.head? ≠ some (.symbol "$") := by
                cases children with
                | nil => simp
                | cons head tail =>
                  intro same
                  cases same
                  exact safeChildren List.mem_cons_self
              cases parsed
              exact ⟨remaining, byte_open inside next guard, stopped⟩
          · simp [hc] at parsed
    | @atom head input suffix token tokens start recognized trace _ =>
      have safe : ReaderToken.symbol "$" ∉ tokens :=
        fun member => ordinary (List.mem_cons_of_mem _ member)
      have atomStep (value : SValue)
          (leaf : byteAtomResult (head :: input) = some (.product [.bytes suffix, .item value]))
          (result : (parseRequestSequence fuel tokens).bind
            (fun pair => some (pair.1, value :: pair.2)) = some (rest, forms)) :
          ∃ remaining, RunsByteSequence (head :: input) remaining forms ∧ ByteRemainder remaining rest := by
        cases h : parseRequestSequence fuel tokens with
        | none => simp [h] at result
        | some pair =>
          obtain ⟨r, vs⟩ := pair
          rw [h, Option.bind_some] at result
          cases result
          obtain ⟨remaining, next, stopped⟩ := ih trace h safe
          exact ⟨remaining, byte_atom start value leaf next, stopped⟩
      cases token with
      | symbol name => exact atomStep (.symbol name) (byteAtomResult_symbol recognized) parsed
      | decimal n => exact atomStep (.integer n) (byteAtomResult_decimal recognized) parsed
      | _ => unfold recognizeByteAtom at recognized; split at recognized <;> cases recognized

/-- Evaluate the pinned sequence dispatch after byte recognition. On the
exact request its returned remainder is empty, so no offset reconstruction
is needed to translate the result back to bytes. -/
public theorem exact_pinned_sequence_refines (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    (scanRequestTokens parenthesizedRequestBytes).bind (runSequence fuel) =
        some ([], [wireValue snapshotWire]) ∧
      parseRequestBytes fuel parenthesizedRequestBytes = some ([], [wireValue snapshotWire]) := by
  refine ⟨?_, exact_request_byte_parse fuel enough⟩
  have parsed := exact_request_parse_result fuel enough
  rw [exact_request_tokens, Option.bind_some] at parsed
  rw [exact_request_scan_tokens, Option.bind_some]
  have checked : (emitReaderTokens requestForm []).all (leafMatches []) = true :=
    List.all_eq_true.mpr fun token member =>
      leaf_matches_of_transport [] token (List.all_eq_true.mp exact_leaf_domain token member)
  rw [runSequence, ite_eq_left checked]
  exact (sequence_refines fuel _ _ _ parsed exact_request_no_splices).1

/-- The generated dispatcher supplies the singleton expected by `sd.one`
after the modeled YACC `compile` checks the remainder. -/
public theorem exact_pinned_sequence_compile (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    finishRequestParse ((scanRequestTokens parenthesizedRequestBytes).bind (runSequence fuel)) =
      some [wireValue snapshotWire] := by
  rw [(exact_pinned_sequence_refines fuel enough).1]
  rfl

/-- Compose the full-byte atom trace with the generated dispatcher. -/
public theorem exact_pinned_request_execution (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    ∃ tokens, RecognizesRequest parenthesizedRequestBytes.data.toList tokens ∧
      runSequence fuel tokens = some ([], [wireValue snapshotWire]) ∧
      parseRequestBytes fuel parenthesizedRequestBytes = some ([], [wireValue snapshotWire]) := by
  obtain ⟨dispatcher, modeled⟩ := exact_pinned_sequence_refines fuel enough
  rw [exact_request_scan_tokens, Option.bind_some] at dispatcher
  exact ⟨_, exact_request_recognition, dispatcher, modeled⟩

/-- The generated sequence body calls its generated atom helpers directly
on the original byte stream and consumes the whole request. -/
public theorem exact_pinned_byte_sequence (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    RunsByteSequence parenthesizedRequestBytes.data.toList [] [wireValue snapshotWire] := by
  have parsed := exact_request_parse_result fuel enough
  rw [exact_request_tokens, Option.bind_some] at parsed
  obtain ⟨rest, run, _, empty, _⟩ :=
    byte_sequence_refines fuel exact_request_recognition parsed exact_request_no_splices
  simpa only [empty rfl] using run

/-- The generated `compile` consumes the checked parser result and
hands its singleton output to the modeled `sd.one` selection. -/
public theorem exact_pinned_byte_compile (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    RunsByteCompile parenthesizedRequestBytes.data.toList [wireValue snapshotWire] ∧
      selectInertForm [wireValue snapshotWire] = some (wireValue snapshotWire) :=
  ⟨compile_of_empty_remainder (exact_pinned_byte_sequence fuel enough), rfl⟩

/-- The original reader entry point passes its byte-converted string to the
checked grammar and returns the singleton without further evaluation. -/
public theorem exact_pinned_unprocessed_reader (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) (source : String)
    (bytes : source.toUTF8.data.toList = parenthesizedRequestBytes.data.toList) :
    RunsUnprocessedReader source [wireValue snapshotWire] := by
  refine ⟨source.toUTF8.data.toList, _, _, rfl, stringBytes_utf8 source, rfl, ?_, rfl⟩
  rw [bytes]
  exact (exact_pinned_byte_compile fuel enough).1

public def byteListArg (xs : List UInt8) : SValue :=
  .list (xs.map fun byte => .integer byte.toNat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem snapshot_ascii :
    (wireByteLeaves snapshotWire).all (fun b => b.data.toList.all fun x => x.toNat < 128) = true := by
  decide +kernel

private theorem ascii_utf8 (external : String → List SValue → Option SValue)
    (empty : external "lj.utf8?" [.list []] = some (.symbol "true"))
    (step : ∀ (b : UInt8) (bs : List UInt8), b.toNat < 128 →
      external "lj.utf8?" [byteListArg (b :: bs)] = external "lj.utf8?" [byteListArg bs])
    (xs : List UInt8) (h : xs.all (fun b => b.toNat < 128) = true) :
    external "lj.utf8?" [byteListArg xs] = some (.symbol "true") := by
  induction xs with
  | nil => exact empty
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [step b bs h.1, ih h.2]

public theorem exact_pinned_reader_decoder (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) (source : String)
    (bytes : source.toUTF8.data.toList = parenthesizedRequestBytes.data.toList)
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (empty : external "lj.utf8?" [.list []] = some (.symbol "true"))
    (step : ∀ (b : UInt8) (bs : List UInt8), b.toNat < 128 →
      external "lj.utf8?" [byteListArg (b :: bs)] = external "lj.utf8?" [byteListArg bs])
    (convert : ∀ bytes ∈ wireByteLeaves snapshotWire,
      external "lj.bytes-string" [byteArgument bytes] = some (.string (String.fromUTF8Lossy bytes))) :
    RunsUnprocessedReader source [wireValue snapshotWire] ∧
    ∃ value, selectInertForm [wireValue snapshotWire] = some value ∧
      LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
        (fun _ => value) external LynxTest.ShenSelfKillSingle.snapshot := by
  refine ⟨exact_pinned_unprocessed_reader fuel enough source bytes, wireValue snapshotWire, rfl, ?_⟩
  intro out decoded
  change external "lj.decode-json" [wireValue snapshotWire] = some out at decoded
  have valid : ∀ b ∈ wireByteLeaves snapshotWire,
      external "lj.utf8?" [byteArgument b] = some (.symbol "true") :=
    fun b mem => ascii_utf8 external empty step b.data.toList (List.all_eq_true.mp snapshot_ascii b mem)
  exact (decoded_wire_agrees_scoped byteArgument String.fromUTF8Lossy external clause
    snapshot_reads_wire valid convert).symm.trans decoded

public theorem exact_pinned_reader_raw_codec (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) (source : String)
    (bytes : source.toUTF8.data.toList = parenthesizedRequestBytes.data.toList)
    (external : String → List SValue → Option SValue)
    (clause : ∀ input, external "lj.decode-json" [input] = runDecoderClause external input)
    (empty : external "lj.utf8?" [.list []] = some (.symbol "true"))
    (step : ∀ (b : UInt8) (bs : List UInt8), b.toNat < 128 →
      external "lj.utf8?" [byteListArg (b :: bs)] = external "lj.utf8?" [byteListArg bs])
    (rec : SValue → Option (List UInt8))
    (nstring : Int → Option (List UInt8))
    (cn : List UInt8 → List UInt8 → Option (List UInt8))
    (byteClause : ∀ input, rec input = LynxTest.ShenCodecBytes.runClause rec nstring cn input)
    (nativeN : ∀ b : UInt8, nstring b.toNat = some [b])
    (nativeCn : ∀ a b, cn a b = some (a ++ b))
    (bridge : ∀ input, external "lj.bytes-string" [input] =
      (rec input).map (fun raw => .string (String.fromUTF8Lossy ⟨raw.toArray⟩))) :
    RunsUnprocessedReader source [wireValue snapshotWire] ∧
    ∃ value, selectInertForm [wireValue snapshotWire] = some value ∧
      LynxTest.ShenSelfKillDecoder.NativeDecoderAgrees String.toByteArray String.fromUTF8Lossy
        (fun _ => value) external LynxTest.ShenSelfKillSingle.snapshot :=
  exact_pinned_reader_decoder fuel enough source bytes external clause empty step
    (fun b _ => LynxTest.ShenCodecBytes.final_conversion rec nstring cn external
      byteClause nativeN nativeCn bridge b)

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.ShenReaderKLambda

end LynxTest.ShenReaderKLambda
