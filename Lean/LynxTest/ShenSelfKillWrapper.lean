module

public import LynxTest.ShenSelfKillSourceCompare
meta import LynxTest.ProofAudit

/-! Source-linked model of the generated candidate wrapper. The snapshot,
JSON decoder and comparator are explicit callbacks: this does not prove that
the native reader or runtime implements them. -/
@[expose] public section
namespace LynxTest.ShenSelfKillWrapper

open Lynx.Shen.GeneratedShenSyntax

def source : String := include_str "../../Shen/shen/self_kill_single_wrapper.shen"

def wrapper : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let c := Syntax.call; let n := Syntax.number; let w := Syntax.wildcard
  let certificate := l [l [quoted "Elixir.SelfKillProofsTest.laws",
    quoted "self_kill_is_final", n 0, l [t "self-kill-all-runs", n 2, n 64]]]
  let body := c "scx.source-compare" [l [c "lj.decode-json" [v "Input"],
    c "lj.decode-json" [c "scx.single-snapshot" [n 0]]]]
  return ⟨"scx.single-candidate", [
    ⟨[v "Input", quoted "ensures", certificate], body⟩,
    ⟨[w, w, w], l [t "rejected"]⟩]⟩

/-- Only the syntax forms present in this wrapper are rendered. Quoted tokens
are preserved verbatim; the wrapper contains no escapes or whitespace in
quoted strings. -/
def renderTree : Nat → Syntax → String
  | 0, _ => ""
  | _ + 1, .token s => s
  | _ + 1, .variable s => s
  | _ + 1, .number 0 => "0"
  | _ + 1, .number 2 => "2"
  | _ + 1, .number 64 => "64"
  | _ + 1, .number _ => ""
  | _ + 1, .wildcard => "_"
  | n + 1, .list xs =>
      "[" ++ xs.foldr (fun x acc => renderTree n x ++ " " ++ acc) "" ++ "]"
  | n + 1, .call name xs =>
      "(" ++ name ++ " " ++ xs.foldr (fun x acc => renderTree n x ++ " " ++ acc) "" ++ ")"
  | _, _ => ""

def renderWrapper : String :=
  "(define " ++ wrapper.name ++ " " ++
    wrapper.clauses.foldr (fun clause acc =>
      clause.patterns.foldr (fun p a => renderTree 32 p ++ " " ++ a) "" ++
      "-> " ++ renderTree 32 clause.body ++ " " ++ acc) "" ++ ")"

/-- Lexer for this unescaped, no-spaces-in-quoted-strings fragment. Unlike
`lex`, quotation marks are retained in tokens. Backslashes are rejected. -/
def lexWrapperChars : List Char → String → List String → Option (List String)
  | [], current, output => some ((if current = "" then output else current :: output).reverse)
  | c :: rest, current, output =>
    if c = '\\' then none
    else if c = ' ' || c = '\n' || c = '\r' || c = '\t' then
      lexWrapperChars rest "" (if current = "" then output else current :: output)
    else if c = '(' || c = ')' || c = '[' || c = ']' || c = '|' then
      let output := if current = "" then output else current :: output
      lexWrapperChars rest "" (String.singleton c :: output)
    else lexWrapperChars rest (current.push c) output

def lexWrapper (text : String) := lexWrapperChars text.toList "" []

/-- Compare the whole generated wrapper file with the rendered syntax model. -/
def sourceMatchesWrapper : Bool :=
  (lexWrapper source != none) && (lexWrapper source == lexWrapper renderWrapper)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrapper_source_tokens : sourceMatchesWrapper = true := by decide +kernel

def expectedCertificate : SValue :=
  .list [.list [.string "Elixir.SelfKillProofsTest.laws", .string "self_kill_is_final",
    .integer 0, .list [.symbol "self-kill-all-runs", .integer 2, .integer 64]]]

def runWrapper (external : String → List SValue → Option SValue)
    (args : List SValue) : Option SValue :=
  if sourceMatchesWrapper then do
    let (body, bindings) ← chooseStepClause wrapper.clauses args
    evalStep external 16 body bindings
  else none

set_option maxHeartbeats 2000000 in
/-- The actual wrapper's matching branch invokes the three explicit
boundaries in source order. -/
theorem wrapper_selected (external : String → List SValue → Option SValue)
    (input decodedInput snapshot decodedSnapshot : SValue)
    (decodeInput : external "lj.decode-json" [input] = some decodedInput)
    (getSnapshot : external "scx.single-snapshot" [.integer 0] = some snapshot)
    (decodeSnapshot : external "lj.decode-json" [snapshot] = some decodedSnapshot) :
    runWrapper external [input, .string "ensures", expectedCertificate] =
      external "scx.source-compare" [.list [decodedInput, decodedSnapshot]] := by
  rw [runWrapper, wrapper_source_tokens]
  simp [wrapper, expectedCertificate, quoted, chooseStepClause, matchStepArgs,
    matchStep, matchStepList, Lynx.Shen.GeneratedShenSyntax.bind, lookup,
    evalStep, callStep, stepProcedures, eventProcedure, indexProcedure,
    stepValuesProcedure, stepProcedure, decodeInput, getSnapshot, decodeSnapshot]

/-- At the source-modeled wrapper boundary, the selected branch and the
source-modeled comparator jointly identify the complete decoded input with
the decoded snapshot. The all-runs result concerns the separately reconstructed
single-law program, not an arbitrary native input. -/
theorem wrapper_accepts_only_equal_and_all_runs
    (external : String → List SValue → Option SValue)
    (equal : SValue → SValue → Bool)
    (sound : ∀ left right, equal left right = true → left = right)
    (input decodedInput snapshot decodedSnapshot : SValue)
    (decodeInput : external "lj.decode-json" [input] = some decodedInput)
    (getSnapshot : external "scx.single-snapshot" [.integer 0] = some snapshot)
    (decodeSnapshot : external "lj.decode-json" [snapshot] = some decodedSnapshot)
    (compare : external "scx.source-compare" [.list [decodedInput, decodedSnapshot]] =
      LynxTest.ShenSelfKillSourceCompare.evaluateSource equal (.list [decodedInput, decodedSnapshot]))
    (accepted : runWrapper external [input, .string "ensures", expectedCertificate] =
      some (.list [.symbol "candidate-only", .symbol "all-runs"])) :
    decodedInput = decodedSnapshot ∧
    Lynx.concurrent
      (Lynx.apply (fun dispatch =>
        LynxTest.ShenSelfKillReconstruct.denote dispatch LynxTest.ShenSelfKillReconstruct.expectation)
        LynxTest.ShenSelfKillSingle.singleTable 2) (.ok (.atom "true")) := by
  rw [wrapper_selected external input decodedInput snapshot decodedSnapshot
    decodeInput getSnapshot decodeSnapshot, compare] at accepted
  exact ⟨LynxTest.ShenSelfKillSourceCompare.source_accepts_only_equal
    equal sound decodedInput decodedSnapshot accepted, LynxTest.ShenSelfKillSingle.single_all_runs⟩

end LynxTest.ShenSelfKillWrapper

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillWrapper
