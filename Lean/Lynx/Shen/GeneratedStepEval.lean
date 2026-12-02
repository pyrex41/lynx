module

public import Lynx.Shen.GeneratedStepSource

/-! A bounded interpretation of the exact portable step-decoder clauses.
Object-field operations are callbacks. Quoted pattern literals are restricted
to the unescaped canonical source spellings checked in the source module. -/
namespace Lynx.Shen.GeneratedShenSyntax

mutual
  @[expose] public def matchStep (pattern : Syntax) (value : SValue) (bindings : Bindings) : Option Bindings :=
    match pattern, value with
    | .token text, .symbol actual => if text = actual then some bindings else none
    | .token text, .string actual => if text = "\"" ++ actual ++ "\"" then some bindings else none
    | .number expected, .integer actual => if Int.ofNat expected = actual then some bindings else none
    | .variable name, value => bind name value bindings
    | .wildcard, _ => some bindings
    | .list patterns, .list values => matchStepList patterns values bindings
    | _, _ => none
  @[expose] public def matchStepList (patterns : List Syntax) (values : List SValue) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], [] => some bindings
    | p :: ps, v :: vs => do
      let next ← matchStep p v bindings
      matchStepList ps vs next
    | _, _ => none
end

@[expose] public def matchStepArgs : List Syntax → List SValue → Bindings → Option Bindings
  | [], [], bindings => some bindings
  | p :: ps, v :: vs, bindings => do
    let next ← matchStep p v bindings
    matchStepArgs ps vs next
  | _, _, _ => none

@[expose] public def chooseStepClause : List Clause → List SValue → Option (Syntax × Bindings)
  | [], _ => none
  | clause :: rest, args =>
    match matchStepArgs clause.patterns args [] with
    | some bindings => some (clause.body, bindings)
    | none => chooseStepClause rest args

/-- The only quoted literals evaluated as expressions in this source are the
field keys `index` and `event`; all others occur solely in patterns. -/
@[expose] public def stepToken (text : String) : SValue :=
  if text = "\"index\"" then .string "index"
  else if text = "\"event\"" then .string "event"
  else .symbol text

mutual
  @[expose] public def evalStep (external : String → List SValue → Option SValue) :
      Nat → Syntax → Bindings → Option SValue
    | 0, _, _ => none
    | fuel + 1, expression, bindings =>
      match expression with
      | .token text => some (stepToken text)
      | .number n => some (.integer n)
      | .variable name => lookup name bindings
      | .wildcard => none
      | .list expressions => (expressions.mapM (fun e => evalStep external fuel e bindings)).map SValue.list
      | .call "if" [test, yes, no] => do
        let condition ← evalStep external fuel test bindings
        match condition with
        | .symbol "true" => evalStep external fuel yes bindings
        | .symbol "false" => evalStep external fuel no bindings
        | _ => none
      | .call "string?" [expression] => do
        let value ← evalStep external fuel expression bindings
        pure (match value with | .string _ => .symbol "true" | _ => .symbol "false")
      | .call name args => do
        let values ← args.mapM (fun e => evalStep external fuel e bindings)
        callStep external fuel name values
      | _ => none
  @[expose] public def callStep (external : String → List SValue → Option SValue) :
      Nat → String → List SValue → Option SValue
    | 0, _, _ => none
    | fuel + 1, name, args =>
      match stepProcedures.find? (fun p => p.name == name) with
      | none => external name args
      | some procedure => do
        let (body, bindings) ← chooseStepClause procedure.clauses args
        evalStep external fuel body bindings
end

@[expose] public def stepSourcesOk : Bool :=
  stepSourceMatches eventSource eventProcedure && stepSourceMatches indexSource indexProcedure &&
  stepSourceMatches stepSource stepProcedure && stepSourceMatches stepValuesSource stepValuesProcedure

public theorem step_sources_ok : stepSourcesOk = true := by
  simp only [stepSourcesOk, event_source_exact, index_source_exact, step_source_exact,
    stepValues_source_exact, Bool.and_self]

@[expose] public def runStepSource (external : String → List SValue → Option SValue)
    (fuel : Nat) (name : String) (args : List SValue) : Option SValue :=
  if stepSourcesOk then callStep external fuel name args else none

public theorem step_source_run (external : String → List SValue → Option SValue)
    (fuel : Nat) (name : String) (args : List SValue) :
    runStepSource external fuel name args = callStep external fuel name args := by
  simp [runStepSource, step_sources_ok]

end Lynx.Shen.GeneratedShenSyntax
