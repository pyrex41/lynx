module

public import Lynx.Shen.GeneratedFieldSource

/-! Bounded interpretation of the field helper clauses. Repeated variables and
membership are interpreted on string keys, the supported step-object scope. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def sameFieldKey : SValue → SValue → Bool
  | .string left, .string right => left == right
  | _, _ => false

@[expose] public def bindField (name : String) (value : SValue) (bindings : Bindings) : Option Bindings :=
  match lookup name bindings with
  | none => some ((name, value) :: bindings)
  | some previous => if sameFieldKey previous value then some bindings else none

mutual
  @[expose] public def matchField (pattern : Syntax) (value : SValue) (bindings : Bindings) : Option Bindings :=
    match pattern, value with
    | .token text, .symbol actual => if text = actual then some bindings else none
    | .number expected, .integer actual => if Int.ofNat expected = actual then some bindings else none
    | .variable name, value => bindField name value bindings
    | .wildcard, _ => some bindings
    | .list patterns, .list values => matchFieldList patterns values bindings
    | .prefix patterns .wildcard, .list values => matchFieldPrefix patterns values none bindings
    | .prefix patterns (.variable name), .list values => matchFieldPrefix patterns values (some name) bindings
    | _, _ => none
  @[expose] public def matchFieldList (patterns : List Syntax) (values : List SValue) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], [] => some bindings
    | p :: ps, v :: vs => do
      let next ← matchField p v bindings
      matchFieldList ps vs next
    | _, _ => none
  @[expose] public def matchFieldPrefix (patterns : List Syntax) (values : List SValue)
      (tail : Option String) (bindings : Bindings) : Option Bindings :=
    match patterns, values with
    | [], values => match tail with
      | none => some bindings
      | some name => bindField name (.list values) bindings
    | p :: ps, v :: vs => do
      let next ← matchField p v bindings
      matchFieldPrefix ps vs tail next
    | _, _ => none
end

@[expose] public def matchFieldArgs : List Syntax → List SValue → Bindings → Option Bindings
  | [], [], bindings => some bindings
  | p :: ps, v :: vs, bindings => do
    let next ← matchField p v bindings
    matchFieldArgs ps vs next
  | _, _, _ => none

@[expose] public def chooseFieldClause : List Clause → List SValue → Option (Syntax × Bindings)
  | [], _ => none
  | clause :: rest, args =>
    match matchFieldArgs clause.patterns args [] with
    | some bindings => some (clause.body, bindings)
    | none => chooseFieldClause rest args

@[expose] public def fieldMember (key : SValue) (values : List SValue) : Bool :=
  values.any (sameFieldKey key)

mutual
  @[expose] public def evalField : Nat → Syntax → Bindings → Option SValue
    | 0, _, _ => none
    | fuel + 1, expression, bindings =>
      match expression with
      | .token text => some (.symbol text)
      | .number n => some (.integer n)
      | .variable name => lookup name bindings
      | .wildcard => none
      | .list expressions => (expressions.mapM (fun e => evalField fuel e bindings)).map SValue.list
      | .prefix expressions tail => do
        let values ← expressions.mapM (fun e => evalField fuel e bindings)
        let .list rest ← evalField fuel tail bindings | none
        pure (.list (values ++ rest))
      | .call "and" [left, right] => do
        let condition ← evalField fuel left bindings
        match condition with
        | .symbol "true" => evalField fuel right bindings
        | .symbol "false" => some (.symbol "false")
        | _ => none
      | .call "not" [expression] => do
        let condition ← evalField fuel expression bindings
        match condition with
        | .symbol "true" => some (.symbol "false")
        | .symbol "false" => some (.symbol "true")
        | _ => none
      | .call "string?" [expression] => do
        let value ← evalField fuel expression bindings
        pure (match value with | .string _ => .symbol "true" | _ => .symbol "false")
      | .call "element?" [key, values] => do
        let key ← evalField fuel key bindings
        let .list values ← evalField fuel values bindings | none
        pure (boolValue (fieldMember key values))
      | .call name args => do
        let values ← args.mapM (fun e => evalField fuel e bindings)
        callField fuel name values
      | _ => none
  @[expose] public def callField : Nat → String → List SValue → Option SValue
    | 0, _, _ => none
    | fuel + 1, name, args => do
      let procedure ← fieldProcedures.find? (fun p => p.name == name)
      let (body, bindings) ← chooseFieldClause procedure.clauses args
      evalField fuel body bindings
end

@[expose] public def fieldSourcesOk : Bool :=
  procedureSourceMatches entriesSource entriesProcedure && procedureSourceMatches getListSource getListProcedure &&
  procedureSourceMatches getSource getProcedure && procedureSourceMatches keysOkSource keysOkProcedure &&
  procedureSourceMatches fieldsSource fieldsProcedure

public theorem field_sources_ok : fieldSourcesOk = true := by
  simp only [fieldSourcesOk, entries_source_tokens, getList_source_tokens, get_source_tokens,
    keysOk_source_tokens, fields_source_tokens, Bool.and_self]

@[expose] public def runFieldSource (fuel : Nat) (name : String) (args : List SValue) : Option SValue :=
  if fieldSourcesOk then callField fuel name args else none

public theorem field_source_run (fuel : Nat) (name : String) (args : List SValue) :
    runFieldSource fuel name args = callField fuel name args := by
  simp [runFieldSource, field_sources_ok]

end Lynx.Shen.GeneratedShenSyntax
