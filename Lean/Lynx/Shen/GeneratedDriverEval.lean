module

public import Lynx.Shen.GeneratedDriverSource
public import Lynx.Shen.PortableEventEquality

/-! Bounded interpretation of the source-linked diagnostic driver clauses.
External operations are callbacks; their semantic contracts are separate. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def driverProcedures : List Procedure :=
  [replayProcedure, startRouteProcedure, stepFoundProcedure, nextProcedure, stepRouteProcedure,
    transitionFoundProcedure, eventMatchesProcedure, selectedProcedure, selectionRouteProcedure, finishedProcedure]

/-- A repeated variable tests equality with the earlier binding, as used by
`cr.event-matches?`; other variables introduce a binding. -/
@[expose] public def bindDriver (name : String) (value : SValue) (bindings : Bindings) : Option Bindings :=
  match lookup name bindings with
  | none => some ((name, value) :: bindings)
  | some previous => if samePortableEvent previous value then some bindings else none

mutual
  @[expose] public def matchDriver (pattern : Syntax) (value : SValue) (bindings : Bindings) : Option Bindings :=
    match pattern, value with
    | .token text, .symbol actual => if text = actual then some bindings else none
    | .number expected, .integer actual => if Int.ofNat expected = actual then some bindings else none
    | .variable name, value => bindDriver name value bindings
    | .wildcard, _ => some bindings
    | .list patterns, .list values => matchDriverList patterns values bindings
    | .prefix patterns .wildcard, .list values => matchDriverPrefix patterns values none bindings
    | .prefix patterns (.variable name), .list values => matchDriverPrefix patterns values (some name) bindings
    | _, _ => none
  @[expose] public def matchDriverList (patterns : List Syntax) (values : List SValue) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], [] => some bindings
    | p :: ps, v :: vs => do
      let next ← matchDriver p v bindings
      matchDriverList ps vs next
    | _, _ => none
  @[expose] public def matchDriverPrefix (patterns : List Syntax) (values : List SValue)
      (tail : Option String) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], values => match tail with
      | none => some bindings
      | some name => bindDriver name (.list values) bindings
    | p :: ps, v :: vs => do
      let next ← matchDriver p v bindings
      matchDriverPrefix ps vs tail next
    | _, _ => none
end

@[expose] public def matchDriverArgs : List Syntax → List SValue → Bindings → Option Bindings
  | [], [], bindings => some bindings
  | p :: ps, v :: vs, bindings => do
    let next ← matchDriver p v bindings
    matchDriverArgs ps vs next
  | _, _, _ => none

@[expose] public def chooseDriverClause : List Clause → List SValue → Option (Syntax × Bindings)
  | [], _ => none
  | clause :: rest, args =>
    match matchDriverArgs clause.patterns args [] with
    | some bindings => some (clause.body, bindings)
    | none => chooseDriverClause rest args

/-- The only source-level equality expression compares a trace with `[]`.
Repeated event variables are checked separately by `samePortableEvent`. -/
@[expose] public def driverEquals (left right : SValue) : Bool :=
  match left, right with
  | .string left, .string right => left == right
  | .list [], .list [] => true
  | _, .list [] => false
  | x, y => samePortableEvent x y

@[expose] public def boolValue (value : Bool) : SValue := .symbol (if value then "true" else "false")

mutual
  @[expose] public def evalDriver (external : String → List SValue → Option SValue) :
      Nat → Syntax → Bindings → Option SValue
    | 0, _, _ => none
    | fuel + 1, expression, bindings =>
      match expression with
      | .token text => some (.symbol text)
      | .number n => some (.integer n)
      | .variable name => lookup name bindings
      | .wildcard => none
      | .list expressions => (expressions.mapM (fun e => evalDriver external fuel e bindings)).map SValue.list
      | .prefix expressions tail => do
        let values ← expressions.mapM (fun e => evalDriver external fuel e bindings)
        let .list rest ← evalDriver external fuel tail bindings | none
        pure (.list (values ++ rest))
      | .append left right => do
        let .list xs ← evalDriver external fuel left bindings | none
        let .list ys ← evalDriver external fuel right bindings | none
        pure (.list (xs ++ ys))
      | .ifEqual .. => none
      | .call "if" [test, yes, no] => do
        let condition ← evalDriver external fuel test bindings
        match condition with
        | .symbol "true" => evalDriver external fuel yes bindings
        | .symbol "false" => evalDriver external fuel no bindings
        | _ => none
      | .call "=" [left, right] => do
        let x ← evalDriver external fuel left bindings
        let y ← evalDriver external fuel right bindings
        pure (boolValue (driverEquals x y))
      | .call ">" [left, right] => do
        let .integer x ← evalDriver external fuel left bindings | none
        let .integer y ← evalDriver external fuel right bindings | none
        pure (boolValue (x > y))
      | .call "-" [left, right] => do
        let .integer x ← evalDriver external fuel left bindings | none
        let .integer y ← evalDriver external fuel right bindings | none
        pure (.integer (x - y))
      | .call name args => do
        let values ← args.mapM (fun e => evalDriver external fuel e bindings)
        callDriver external fuel name values
  @[expose] public def callDriver (external : String → List SValue → Option SValue) :
      Nat → String → List SValue → Option SValue
    | 0, _, _ => none
    | fuel + 1, name, args =>
      match driverProcedures.find? (fun p => p.name == name) with
      | none => external name args
      | some procedure => do
        let (body, bindings) ← chooseDriverClause procedure.clauses args
        evalDriver external fuel body bindings
end

end Lynx.Shen.GeneratedShenSyntax
