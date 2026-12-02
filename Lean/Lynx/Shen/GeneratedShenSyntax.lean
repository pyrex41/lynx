module

public import Lynx.Shen.SingleRootReplayGenerated

/-! An intentionally small syntax model for the actual generated self, send, handle
and return rules. This is not an implementation of the full Shen language. -/
namespace Lynx.Shen.GeneratedShenSyntax

/-- Syntax used by the generated rule bodies. Variables are explicitly
identified, unlike tokens such as `process` and numeric literals. -/
public inductive Syntax where
  | token (text : String)
  | number (value : Nat)
  | variable (name : String)
  | list (items : List Syntax)
  | prefix (items : List Syntax) (tail : Syntax)
  | append (left right : Syntax)
  | wildcard
  | call (name : String) (args : List Syntax)
  | ifEqual (left right yes no : Syntax)
  deriving Repr

/-- Untrusted host values are intentionally not modeled: these are finite
representations of the proper lists, symbols, numbers and strings in this
closed machine fragment. -/
public inductive SValue where
  | symbol (text : String)
  | integer (value : Int)
  | string (text : String)
  | list (items : List SValue)
  deriving Repr, BEq

public abbrev Bindings := List (String × SValue)

@[expose] public def lookup (key : String) : Bindings → Option SValue
  | [] => none
  | (name, value) :: rest => if key = name then some value else lookup key rest

/-- The selected patterns use each variable exactly once. Existing names are
rejected; this model does not claim general Shen nonlinear-pattern semantics. -/
@[expose] public def bind (name : String) (value : SValue) (bindings : Bindings) : Option Bindings :=
  match lookup name bindings with
  | none => some ((name, value) :: bindings)
  | some _ => none

mutual
  /-- Match the restricted first-order patterns against proper values. -/
  @[expose] public def matchPattern (pattern : Syntax) (value : SValue) (bindings : Bindings) : Option Bindings :=
    match pattern, value with
    | .token text, .symbol actual => if text = actual then some bindings else none
    | .number expected, .integer actual => if Int.ofNat expected = actual then some bindings else none
    | .variable name, value => bind name value bindings
    | .wildcard, _ => some bindings
    | .list patterns, .list values => matchList patterns values bindings
    | .prefix patterns (.variable name), .list values => matchPrefix patterns values name bindings
    | _, _ => none

  @[expose] public def matchList (patterns : List Syntax) (values : List SValue) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], [] => some bindings
    | p :: ps, v :: vs => do
      let next ← matchPattern p v bindings
      matchList ps vs next
    | _, _ => none

  @[expose] public def matchPrefix (patterns : List Syntax) (values : List SValue)
      (tail : String) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], values => bind tail (.list values) bindings
    | p :: ps, v :: vs => do
      let next ← matchPattern p v bindings
      matchPrefix ps vs tail next
    | _, _ => none
end

mutual
  /-- Evaluate list construction and variable substitution in the restricted
rule body. Prefix tails must evaluate to proper lists. -/
  @[expose] public def evaluate (expression : Syntax) (bindings : Bindings) : Option SValue :=
    match expression with
    | .token text => some (.symbol text)
    | .number n => some (.integer n)
    | .variable name => lookup name bindings
    | .list expressions => (evaluateList expressions bindings).map SValue.list
    | .wildcard | .call .. | .ifEqual .. => none
    | .append left right => do
      let .list xs ← evaluate left bindings | none
      let .list ys ← evaluate right bindings | none
      pure (.list (xs ++ ys))
    | .prefix expressions tail => do
      let values ← evaluateList expressions bindings
      let .list rest ← evaluate tail bindings | none
      pure (.list (values ++ rest))

  @[expose] public def evaluateList (expressions : List Syntax) (bindings : Bindings) : Option (List SValue) :=
    match expressions with
    | [] => some []
    | e :: es => do
      let v ← evaluate e bindings
      let vs ← evaluateList es bindings
      pure (v :: vs)
end

public structure Rule where
  name : String
  pattern : Syntax
  body : Syntax
  deriving Repr

/-- Ordered two-clause rule: the generated fallback always returns `[]`. -/
@[expose] public def run (rule : Rule) (input : SValue) : Option SValue :=
  match matchPattern rule.pattern input [] with
  | some bindings => evaluate rule.body bindings
  | none => some (.list [])

@[expose] public def selfRule : Rule := Id.run do
  let t := Syntax.token
  let n := Syntax.number
  let v := Syntax.variable
  let l := Syntax.list
  let p := Syntax.prefix
  let pat := l [t "configuration", n 1, l [l [t "process", n 0, v "Env",
    p [l [t "self", v "Name"]] (v "More"), v "Queue", v "Mailbox", t "running"]]]
  let process := l [t "process", n 0, p [l [v "Name", l [t "pid", n 0]]] (v "Env"),
    v "More", v "Queue", v "Mailbox", t "running"]
  let config := l [t "configuration", n 1, l [process]]
  let body := l [l [t "transition", l [t "self", n 0], config]]
  return ⟨"crg.root-self", pat, body⟩

@[expose] public def sendRule : Rule := Id.run do
  let t := Syntax.token
  let n := Syntax.number
  let v := Syntax.variable
  let l := Syntax.list
  let p := Syntax.prefix
  let atom := l [t "atom", v "Message"]
  let send := l [t "send", v "Name", l [t "literal", l [t "pid", n 0]],
    l [t "literal", atom]]
  let pat := l [t "configuration", n 1, l [l [t "process", n 0, v "Env",
    p [send] (v "More"), v "Queue", v "Mailbox", t "running"]]]
  let queue := Syntax.append (v "Queue") (l [l [t "signal", n 0, atom]])
  let process := l [t "process", n 0, p [l [v "Name", atom]] (v "Env"),
    v "More", queue, v "Mailbox", t "running"]
  let config := l [t "configuration", n 1, l [process]]
  let body := l [l [t "transition", l [t "send", n 0, n 0, atom], config]]
  return ⟨"crg.root-send", pat, body⟩

@[expose] public def handleRule : Rule := Id.run do
  let t := Syntax.token
  let n := Syntax.number
  let v := Syntax.variable
  let l := Syntax.list
  let p := Syntax.prefix
  let signal := l [t "signal", n 0, v "Message"]
  let pat := l [t "configuration", n 1, l [l [t "process", n 0, v "Env",
    v "Code", p [signal] (v "Queue"), v "Mailbox", t "running"]]]
  let mailbox := Syntax.append (v "Mailbox") (l [v "Message"])
  let process := l [t "process", n 0, v "Env", v "Code", v "Queue", mailbox, t "running"]
  let config := l [t "configuration", n 1, l [process]]
  let body := l [l [t "transition", l [t "handle", n 0, n 0, v "Message"], config]]
  return ⟨"crg.root-handle", pat, body⟩

@[expose] public def returnRule : Rule := Id.run do
  let t := Syntax.token
  let n := Syntax.number
  let v := Syntax.variable
  let l := Syntax.list
  let pat := l [t "configuration", n 1, l [l [t "process", n 0, v "Env",
    l [l [t "return", l [t "literal", l [t "atom", v "Result"]]]],
    v "Queue", v "Mailbox", t "running"]]]
  let process := l [t "process", n 0, v "Env", l [], v "Queue", v "Mailbox",
    l [t "done", l [t "atom", v "Result"]]]
  let config := l [t "configuration", n 1, l [process]]
  let body := l [l [t "transition", l [t "exit", n 0, l [t "atom", v "Result"]], config]]
  return ⟨"crg.root-return", pat, body⟩

/-- Fuel bounds syntax depth; the shipped rule trees are far below it. -/
@[expose] public def renderFuel : Nat → Syntax → String
  | 0, _ => ""
  | _ + 1, .token text => text
  | _ + 1, .number n => if n = 0 then "0" else if n = 1 then "1" else "unsupported-number"
  | _ + 1, .variable name => name
  | n + 1, .list items => "[" ++ items.foldr (fun item acc => renderFuel n item ++ " " ++ acc) "" ++ "]"
  | _ + 1, .wildcard => "_"
  | n + 1, .call name args =>
    "(" ++ name ++ " " ++ args.foldr (fun arg acc => renderFuel n arg ++ " " ++ acc) "" ++ ")"
  | n + 1, .ifEqual left right yes no =>
    "(if (= " ++ renderFuel n left ++ " " ++ renderFuel n right ++ ") " ++
      renderFuel n yes ++ " " ++ renderFuel n no ++ ")"
  | n + 1, .append left right =>
    "(append " ++ renderFuel n left ++ " " ++ renderFuel n right ++ ")"
  | n + 1, .prefix items tail =>
    "[" ++ items.foldr (fun item acc => renderFuel n item ++ " " ++ acc) "" ++ " | " ++ renderFuel n tail ++ "]"

@[expose] public def render (tree : Syntax) : String := renderFuel 32 tree

@[expose] public def renderRule (rule : Rule) : String :=
  "(define " ++ rule.name ++ " " ++ render rule.pattern ++ " -> " ++ render rule.body ++ " _ -> [])"

/-- Tokenize the punctuation, arrows and whitespace used by these bodies.
Quoted strings and escapes are rejected; unrecognized extra syntax cannot
match the expected rule tokens. This is a restricted model, not a proof of
the Shen reader or JIT. -/
@[expose] public def lexChars : List Char → String → List String → Option (List String)
  | [], current, output => some ((if current = "" then output else current :: output).reverse)
  | c :: rest, current, output =>
    if c = '"' || c = '\\' then none
    else if c = ' ' || c = '\n' || c = '\r' || c = '\t' then
      lexChars rest "" (if current = "" then output else current :: output)
    else if c = '(' || c = ')' || c = '[' || c = ']' || c = '|' then
      let output := if current = "" then output else current :: output
      lexChars rest "" (String.singleton c :: output)
    else lexChars rest (current.push c) output

@[expose] public def lex (text : String) : Option (List String) := lexChars text.toList "" []

@[expose] public def sourceMatches (source : String) (rule : Rule) : Bool :=
  (lex source != none) && (lex source == lex (renderRule rule))

/-- For all proper-list payloads, interpreting the extracted self rule
constructs the exact root event and PID binding. -/
public theorem run_self (env rest queue mailbox : List SValue) (name : String) :
    run selfRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env,
        .list (.list [.symbol "self", .string name] :: rest), .list queue, .list mailbox, .symbol "running"]]]) =
      some (.list [.list [.symbol "transition", .list [.symbol "self", .integer 0],
        .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
          .list (.list [.string name, .list [.symbol "pid", .integer 0]] :: env),
          .list rest, .list queue, .list mailbox, .symbol "running"]]]]]) := by
  simp [run, selfRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList]

/-- The send pattern checks both the caller PID and the literal target PID,
then appends one signal to the existing queue. -/
public theorem run_send (env rest queue mailbox : List SValue) (name message : String) :
    run sendRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env,
        .list (.list [.symbol "send", .string name, .list [.symbol "literal", .list [.symbol "pid", .integer 0]],
          .list [.symbol "literal", .list [.symbol "atom", .string message]]] :: rest),
        .list queue, .list mailbox, .symbol "running"]]]) =
      some (.list [.list [.symbol "transition", .list [.symbol "send", .integer 0, .integer 0,
        .list [.symbol "atom", .string message]],
        .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
          .list (.list [.string name, .list [.symbol "atom", .string message]] :: env),
          .list rest, .list (queue ++ [.list [.symbol "signal", .integer 0, .list [.symbol "atom", .string message]]]),
          .list mailbox, .symbol "running"]]]]]) := by
  simp [run, sendRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList]

/-- A non-root caller or non-root destination cannot match this rule. -/
public theorem send_rejects_wrong_pid (env rest queue mailbox : List SValue) (name message : String)
    (caller target : Int) (wrong : caller ≠ 0 ∨ target ≠ 0) :
    run sendRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer caller, .list env,
        .list (.list [.symbol "send", .string name, .list [.symbol "literal", .list [.symbol "pid", .integer target]],
          .list [.symbol "literal", .list [.symbol "atom", .string message]]] :: rest),
        .list queue, .list mailbox, .symbol "running"]]]) = some (.list []) := by
  rcases wrong with bad | bad
  · simp [run, sendRule, matchPattern, matchList, Ne.symm bad]
  · simp [run, sendRule, matchPattern, matchList, matchPrefix, bind, Ne.symm bad]

/-- A root signal is removed from the queue and appended to the mailbox. -/
public theorem run_handle (env code queue mailbox : List SValue) (message : SValue) :
    run handleRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env, .list code,
        .list (.list [.symbol "signal", .integer 0, message] :: queue),
        .list mailbox, .symbol "running"]]]) =
      some (.list [.list [.symbol "transition", .list [.symbol "handle", .integer 0, .integer 0, message],
        .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
          .list env, .list code, .list queue, .list (mailbox ++ [message]), .symbol "running"]]]]]) := by
  simp [run, handleRule, matchPattern, matchList, matchPrefix, bind, lookup, evaluate, evaluateList]

/-- Empty queues yield the generated fallback, independently of payloads. -/
public theorem handle_empty (env code mailbox : List SValue) :
    run handleRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env, .list code,
        .list [], .list mailbox, .symbol "running"]]]) = some (.list []) := by
  simp [run, handleRule, matchPattern, matchList, matchPrefix, bind]

/-- The concrete rule accepts only receiver and signal-source PID zero. -/
public theorem handle_rejects_wrong_pid (env code queue mailbox : List SValue)
    (message : SValue) (receiver source : Int) (wrong : receiver ≠ 0 ∨ source ≠ 0) :
    run handleRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer receiver, .list env, .list code,
        .list (.list [.symbol "signal", .integer source, message] :: queue),
        .list mailbox, .symbol "running"]]]) = some (.list []) := by
  rcases wrong with bad | bad
  · simp [run, handleRule, matchPattern, matchList, Ne.symm bad]
  · simp [run, handleRule, matchPattern, matchList, matchPrefix, bind, Ne.symm bad]

/-- For all proper-list payloads, interpreting the extracted return rule emits
the literal exit and retains the diagnostic queue and mailbox. -/
public theorem run_return (env queue mailbox : List SValue) (result : String) :
    run returnRule (.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env,
        .list [.list [.symbol "return", .list [.symbol "literal", .list [.symbol "atom", .string result]]]],
        .list queue, .list mailbox, .symbol "running"]]]) =
      some (.list [.list [.symbol "transition", .list [.symbol "exit", .integer 0, .list [.symbol "atom", .string result]],
        .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
          .list env, .list [], .list queue, .list mailbox,
          .list [.symbol "done", .list [.symbol "atom", .string result]]]]]]]) := by
  simp [run, returnRule, matchPattern, matchList, bind, lookup, evaluate, evaluateList]

end Lynx.Shen.GeneratedShenSyntax
