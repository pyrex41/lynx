module

public import LynxTest.ShenSelfKillReader
meta import LynxTest.ProofAudit

/-! Interpret the generated reader's ordered branch dispatcher and its
helpers over the checked byte scanner's token stream. Leaf recognizers
operate on tokens; recursive sequence calls suspend the interpreter. -/
namespace LynxTest.ShenReaderKLambda

open Lynx.Shen.GeneratedShenSyntax LynxTest.ShenSelfKillReader

private inductive Tree where
  | atom (text : String)
  | list (items : List Tree)

private inductive Code where
  | atom (text : String)
  | empty
  | bind (name : String) (rhs body : Code)
  | branch (test yes no : Code)
  | call0 (name : String)
  | call1 (name : String) (arg : Code)
  | call2 (name : String) (left right : Code)

meta section
open Lean Elab Term

private partial def treeExpr : Tree → MetaM Expr
  | .atom name => pure (mkApp (mkConst ``Code.atom) (toExpr name))
  | .list [] => pure (mkConst ``Code.empty)
  | .list [.atom "let", .atom name, rhs, body] =>
    return mkApp3 (mkConst ``Code.bind) (toExpr name) (← treeExpr rhs) (← treeExpr body)
  | .list [.atom "if", test, yes, no] =>
    return mkApp3 (mkConst ``Code.branch) (← treeExpr test) (← treeExpr yes) (← treeExpr no)
  | .list [.atom "and", left, right] =>
    treeExpr (.list [.atom "if", left, right, .atom "false"])
  | .list [.atom "or", left, right] =>
    treeExpr (.list [.atom "if", left, .atom "true", right])
  | .list [.atom name] => pure (mkApp (mkConst ``Code.call0) (toExpr name))
  | .list [.atom name, arg] =>
    return mkApp2 (mkConst ``Code.call1) (toExpr name) (← treeExpr arg)
  | .list [.atom name, left, right] =>
    return mkApp3 (mkConst ``Code.call2) (toExpr name) (← treeExpr left) (← treeExpr right)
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
  let spaced := (source.replace "(" " ( ").replace ")" " ) "
  let tokens := (spaced.splitOn " ").map String.trimAscii |>.filter (! ·.isEmpty)
  let some (.list [.atom "defun", .atom name, .list params, body]) :=
    readTree tokens.length [[]] (tokens.map (·.toString))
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
end

private def sequenceBody : Code := pinnedSequenceBody
private def helperBodies : List (String × (List String × Code)) := pinnedReaderHelpers

private inductive Value where
  | symbol (name : String)
  | input (tokens : List ReaderToken)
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
  | .openParen => .symbol "40"
  | .closeParen => .symbol "41"
  | .openBracket => .symbol "91"
  | .closeBracket => .symbol "93"
  | .decimal _ => .symbol "digit-start"
  | _ => .symbol "atom-start"

private def boolean (value : Bool) : Value := .symbol (if value then "true" else "false")

/-- Leaf operations on the tokenized fragment. In particular, a token
denotes a complete atom, not a request to rerun a byte recognizer. -/
private def primitive : String → List Value → Option Value
  | "fail", [] => some .failed
  | "=", [.failed, .failed] => some (boolean true)
  | "=", [_, .failed] => some (boolean false)
  | "=", [.symbol left, .symbol right] => some (boolean (left == right))
  | "cons?", [.input tokens] => some (boolean !tokens.isEmpty)
  | "hd", [.input (token :: _)] => some (tokenHead token)
  | "hd", [.pair rest _] | "hd", [.atomPair rest _] => some (.input rest)
  | "hd", [.product (head :: _)] => some head
  | "tail", [.input (_ :: tail)] => some (.input tail)
  | "tl", [.pair _ forms] => some (.product [.output forms])
  | "tl", [.atomPair _ atom] => some (.product [.item atom])
  | "cons", [.input rest, .product [.output forms]] => some (.pair rest forms)
  | "cons", [.input rest, .product [.item atom]] => some (.atomPair rest atom)
  | "cons", [.input rest, .product [.product []]] => some (.pair rest [])
  | "cons", [.input rest, .product [.symbol "shen.skip"]] => some (.pair rest [])
  | "cons", [.item atom, .output forms] => some (.output (atom :: forms))
  | "cons", [.output children, .output forms] => some (.output (.list children :: forms))
  | "cons", [value, .product []] => some (.product [value])
  -- The transport has no splice forms, so only the ordinary list action applies.
  | "shen.add-sexpr", [.output children, .output forms] => some (.output (.list children :: forms))
  | "shen.<sym>", [.input (.symbol name :: tail)] => some (.atomPair tail (.symbol name))
  | "shen.<number>", [.input (.decimal n :: tail)] => some (.atomPair tail (.integer n))
  | "shen.<str>", [.input (.quoted text :: tail)] => some (.atomPair tail (.string text))
  | "shen.<sym>", [.input _] | "shen.<number>", [.input _] | "shen.<str>", [.input _] => some .failed
  | "shen.digit?", [.symbol name] => some (boolean (name == "digit-start"))
  -- Only ordinary transport names are modeled; the special vector spelling is absent.
  | "=", [.item (.symbol _), .symbol "\"<>\""] => some (boolean false)
  | "intern", [.item (.symbol name)] => some (.item (.symbol name))
  | "shen.<singleline>", [.input _] | "shen.<multiline>", [.input _] => some .failed
  | "shen.whitespace?", [.symbol _] => some (boolean false)
  | _, _ => none

private inductive Evaluation where
  | done (value : Option Value)
  | request (input : List ReaderToken) (next : Value → Evaluation)

private def evaluate (call : String → List Value → (Value → Evaluation) → Evaluation) :
    Code → List (String × Value) → (Value → Evaluation) → Evaluation
  | tree, env, yield =>
    match tree with
    | .atom name => yield ((env.lookup name).getD (.symbol name))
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

private def invoke : Nat → String → List Value → (Value → Evaluation) → Evaluation
  | 0, _, _, _ => .done none
  | fuel + 1, name, args, yield =>
    if name == "shen.<s-exprs>" then
      match args with
      | [.input input] => .request input yield
      | _ => .done none
    else
      match helperBodies.lookup name with
      | some (params, body) =>
        if params.length == args.length then evaluate (invoke fuel) body (params.zip args) yield
        else .done none
      | none =>
        match primitive name args with
        | some value => yield value
        | none => .done none

private def resume (recur : List ReaderToken → Option (List ReaderToken × List SValue)) :
    Nat → Evaluation → Option (List ReaderToken × List SValue)
  | _, .done value => value.bind asResult
  | fuel + 1, .request input next => resume recur fuel (next (resultValue (recur input)))
  | 0, .request .. => none

private def beginBranch (input : List ReaderToken) :=
  evaluate (invoke 8) sequenceBody [("V2680", .input input)] (fun value => .done (some value))

private def runBranch (recur : List ReaderToken → Option (List ReaderToken × List SValue))
    (input : List ReaderToken) : Option (List ReaderToken × List SValue) :=
  resume recur 2 (beginBranch input)

public def runSequence : Nat → List ReaderToken → Option (List ReaderToken × List SValue)
  | 0, _ => none
  | fuel + 1, input => runBranch (runSequence fuel) input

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

private theorem branch_paren {recur : List ReaderToken → Option (List ReaderToken × List SValue)}
    {tail after rest : List ReaderToken} {children forms : List SValue}
    (inside : recur tail = some (.closeParen :: after, children))
    (next : recur after = some (rest, forms)) :
    runBranch recur (.openParen :: tail) = some (rest, .list children :: forms) := by
  change resume recur 2 (.request tail _) = _
  simp only [resume, inside]
  change resume recur 1 (.request after _) = _
  simp only [resume, next]
  rfl

end

private theorem sequence_refines (fuel : Nat) (input rest : List ReaderToken)
    (forms : List SValue) (parsed : parseRequestSequence fuel input = some (rest, forms)) :
    runSequence fuel input = some (rest, forms) := by
  induction fuel generalizing input rest forms with
  | zero => cases parsed
  | succ fuel ih =>
    cases input with
    | nil =>
      cases parsed
      exact branch_nil _
    | cons head tail =>
      have atomStep (value : SValue)
          (branch : ∀ {r : List ReaderToken} {vs : List SValue},
            runSequence fuel tail = some (r, vs) →
            runBranch (runSequence fuel) (head :: tail) = some (r, value :: vs))
          (result : (parseRequestSequence fuel tail).bind
            (fun pair => some (pair.1, value :: pair.2)) = some (rest, forms)) :
          runSequence (fuel + 1) (head :: tail) = some (rest, forms) := by
        cases h : parseRequestSequence fuel tail with
        | none => simp [h] at result
        | some pair =>
          obtain ⟨r, vs⟩ := pair
          rw [h, Option.bind_some] at result
          rw [← result]
          exact branch (ih tail r vs h)
      cases head with
      | symbol name => exact atomStep (.symbol name) (branch_symbol name) parsed
      | decimal n => exact atomStep (.integer n) (branch_decimal n) parsed
      | quoted text => exact atomStep (.string text) (branch_quoted text) parsed
      | closeParen =>
        cases parsed
        exact branch_close _ _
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
                rw [← parsed]
                exact branch_paren (ih tail _ _ h) (ih after r vs hnext)
            · simp [hc] at parsed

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
  exact sequence_refines fuel _ _ _ parsed

/-- The generated dispatcher supplies the singleton expected by `sd.one`
after the modeled YACC `compile` checks the remainder. -/
public theorem exact_pinned_sequence_compile (fuel : Nat)
    (enough : sizeOf [wireValue snapshotWire] < fuel) :
    finishRequestParse ((scanRequestTokens parenthesizedRequestBytes).bind (runSequence fuel)) =
      some [wireValue snapshotWire] := by
  rw [(exact_pinned_sequence_refines fuel enough).1]
  rfl

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.ShenReaderKLambda

end LynxTest.ShenReaderKLambda
