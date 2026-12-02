module

import Lynx.Shen.CoreValueArity
import LynxTest.ShenCoreValueArity
import all Lynx.Shen.CoreValueArity

/-! Frozen clause files are compared with live `control.shen` and
`runtime.shen` by `Shen/tests/test_core_value_arity_source.py`. Kernel theorems
check the frozen text and the interpreter below models only the return/bind
handoff. Computation body evaluation and token-bearing Terms are outside scope. -/

namespace LynxTest.ShenCoreValueAritySource

open Lynx Lynx.Shen.CoreValueArity

private def evalReturnSource : String :=
  include_str "../../Shen/shen/core_value_arity_eval_return.shen"
private def bindResultsSource : String :=
  include_str "../../Shen/shen/core_value_arity_bind_results.shen"
private def bindValueSource : String :=
  include_str "../../Shen/shen/core_value_arity_bind_value.shen"
private def afterBindSource : String :=
  include_str "../../Shen/shen/core_value_arity_after_bind.shen"
private def returnValidationSource : String :=
  include_str "../../Shen/shen/core_value_arity_return_validation.shen"
private def bindValidationSource : String :=
  include_str "../../Shen/shen/core_value_arity_bind_validation.shen"

private def evalReturnClause : String :=
  "(define sc.eval-return\n" ++
  "  [Value] -> (if (sc.has-exception-token? Value) [blocked \"raw exception token escaped\"] [ok Value])\n" ++
  "  Values -> (if (sc.values-have-token? Values) [blocked \"raw exception token escaped\"] [values Values]))\n"

private def bindResultsClause : String :=
  "(define sc.bind-results\n" ++
  "  [] [] Env -> Env\n" ++
  "  [Binder | Binders] [Value | Values] Env ->\n" ++
  "    (sc.bind-results Binders Values (sr.bind-value Binder Value Env))\n" ++
  "  _ _ _ -> (sr.fail \"binding arity mismatch after validation\"))\n"

private def bindValueClause : String :=
  "(define sr.bind-value\n" ++
  "  Binder Value Env ->\n" ++
  "    (if (= (sr.get Binder \"kind\") \"wildcard\") Env\n" ++
  "      [[(sr.binder Binder) Value] | Env]))\n"

private def afterBindClause : String :=
  "(define sr.after-bind\n" ++
  "  [ok Value] Binders Body Env Files Module Context Fuel ->\n" ++
  "    (sr.eval Body (sc.bind-results Binders [Value] Env) Files Module Context Fuel)\n" ++
  "  [values Values] Binders Body Env Files Module Context Fuel ->\n" ++
  "    (sr.eval Body (sc.bind-results Binders Values Env) Files Module Context Fuel)\n" ++
  "  Result _ _ _ _ _ _ _ -> Result)\n"

private def returnValidationClause : String :=
  "  \"return\" Node Env _ _ ->\n" ++
  "    (let F (sr.fields! Node [\"kind\" \"values\" \"span\"])\n" ++
  "         Values (sr.array (sr.get Node \"values\"))\n" ++
  "         Width (sr.require (= (length Values) (sc.result-width Env)) \"return arity mismatch\")\n" ++
  "      (sc.values! Values Env))\n"

private def bindValidationClause : String :=
  "  \"bind\" Node Env Files Module ->\n" ++
  "    (let F (sr.fields! Node [\"kind\" \"vars\" \"computation\" \"body\" \"span\"])\n" ++
  "         Variables (sr.array (sr.get Node \"vars\"))\n" ++
  "         B (sc.result-binders Variables)\n" ++
  "         Unique (sr.require (sr.unique? B) \"duplicate bind variable\")\n" ++
  "      (and (sc.comp! (sr.get Node \"computation\") (sc.with-width (length Variables) Env) Files Module)\n" ++
  "           (sc.comp! (sr.get Node \"body\") (append B Env) Files Module)))\n"

private theorem evalReturn_snapshot_exact : evalReturnSource = evalReturnClause := by
  decide +kernel
private theorem bindResults_snapshot_exact : bindResultsSource = bindResultsClause := by
  decide +kernel
private theorem bindValue_snapshot_exact : bindValueSource = bindValueClause := by
  decide +kernel
private theorem afterBind_snapshot_exact : afterBindSource = afterBindClause := by
  decide +kernel
private theorem returnValidation_snapshot_exact : returnValidationSource = returnValidationClause := by
  decide +kernel
private theorem bindValidation_snapshot_exact : bindValidationSource = bindValidationClause := by
  decide +kernel

private inductive OtherOutcome where
  | error
  | blocked
  | rawTokenEscapeBlocked

private inductive EvaluatedResult where
  | one (value : Term)
  | many (values : List Term)
  | other (value : OtherOutcome)

private inductive AfterBindDecision where
  | continueBody (env : List (String × Term))
  | bindingArityFailure
  | passThrough (value : OtherOutcome)

private inductive BindAttempt where
  | validationRejected
  | executed (result : AfterBindDecision)

private def returnView : ShenReturn → EvaluatedResult
  | .one value => .one value
  | .many values => .many values

/-- Restricted interpretation of `sc.eval-return`; the boolean summarizes
the two source token predicates. A raw token becomes a blocked result. -/
private noncomputable def sourceEvalReturn (hasRawToken : Bool) (values : List Term) :
    Option EvaluatedResult :=
  if evalReturnSource = evalReturnClause then
    if hasRawToken then some (.other .rawTokenEscapeBlocked)
    else some (returnView (evalReturn values))
  else none

/-- Direct interpreter for `sc.bind-results` and `sr.bind-value`. This layer
checks positional list shape only. Duplicate-name and width validation happens
before evaluation in `sc.comp-kind!`. -/
private def interpretBindResults : List CoreBinder → List Term →
    List (String × Term) → Option (List (String × Term))
  | [], [], env => some env
  | none :: binders, _ :: values, env => interpretBindResults binders values env
  | some name :: binders, value :: values, env =>
      interpretBindResults binders values ((name, value) :: env)
  | _, _, _ => none

/-- Restricted `sr.after-bind` interpreter: the successful result tags route
to `sc.bind-results`; errors, blocked results, and other outcomes pass through. -/
private def interpretAfterBind (binders : List CoreBinder) (env : List (String × Term)) :
    EvaluatedResult → AfterBindDecision
  | .one value =>
      match interpretBindResults binders [value] env with
      | some bindings => .continueBody bindings
      | none => .bindingArityFailure
  | .many values =>
      match interpretBindResults binders values env with
      | some bindings => .continueBody bindings
      | none => .bindingArityFailure
  | .other result => .passThrough result

private def sourceAfterBind (binders : List CoreBinder) (env : List (String × Term)) :
    EvaluatedResult → AfterBindDecision
  | result =>
      if afterBindSource = afterBindClause &&
          bindResultsSource = bindResultsClause && bindValueSource = bindValueClause then
        interpretAfterBind binders env result
      else .bindingArityFailure

/-- The validation boundary checks raw width (wildcards included) and
uniqueness. It rejects a bad program before `sr.after-bind` executes. -/
private def uniqueNames : List String → Bool
  | [] => true
  | name :: names => !(names.contains name) && uniqueNames names

private def validWidth (binders : List CoreBinder) (width : Nat) : Bool :=
  binders.length == width && uniqueNames (coreNames binders)

private def validateSuccessfulResult (binders : List CoreBinder) : EvaluatedResult → Bool
  | result =>
      if returnValidationSource = returnValidationClause &&
          bindValidationSource = bindValidationClause then
        match result with
        | .one _ => validWidth binders 1
        | .many values => validWidth binders values.length
        | .other _ => true
      else false

private def checkedAfterBind (binders : List CoreBinder) (env : List (String × Term)) :
    EvaluatedResult → BindAttempt
  | result =>
      if validateSuccessfulResult binders result then
        .executed (sourceAfterBind binders env result)
      else .validationRejected

private theorem sourceAfterBind_singleton_routes_to_bind_results
    (binders : List CoreBinder) (env : List (String × Term)) (value : Term) :
    sourceAfterBind binders env (.one value) =
      match interpretBindResults binders [value] env with
      | some bindings => .continueBody bindings
      | none => .bindingArityFailure := by
  simp [sourceAfterBind, afterBind_snapshot_exact, bindResults_snapshot_exact,
    bindValue_snapshot_exact, interpretAfterBind]

private theorem sourceAfterBind_many_routes_to_bind_results
    (binders : List CoreBinder) (env : List (String × Term)) (values : List Term) :
    sourceAfterBind binders env (.many values) =
      match interpretBindResults binders values env with
      | some bindings => .continueBody bindings
      | none => .bindingArityFailure := by
  simp [sourceAfterBind, afterBind_snapshot_exact, bindResults_snapshot_exact,
    bindValue_snapshot_exact, interpretAfterBind]

private theorem sourceAfterBind_other_is_unchanged
    (binders : List CoreBinder) (env : List (String × Term)) (other : OtherOutcome) :
    sourceAfterBind binders env (.other other) = .passThrough other := by
  simp [sourceAfterBind, afterBind_snapshot_exact, bindResults_snapshot_exact,
    bindValue_snapshot_exact, interpretAfterBind]

private theorem singleton_return_routes_with_one_value :
    sourceEvalReturn false [.atom "value"] = some (.one (.atom "value")) := by
  simp [sourceEvalReturn, evalReturn_snapshot_exact, returnView, evalReturn]

private theorem empty_return_routes_with_zero_values :
    sourceEvalReturn false [] = some (.many []) := by
  simp [sourceEvalReturn, evalReturn_snapshot_exact, returnView, evalReturn]

private theorem plural_return_routes_with_all_values :
    sourceEvalReturn false [.atom "left", .atom "right"] =
      some (.many [.atom "left", .atom "right"]) := by
  simp [sourceEvalReturn, evalReturn_snapshot_exact, returnView, evalReturn]

private theorem raw_exception_token_is_blocked_then_passed_through :
    sourceEvalReturn true [.atom "ordinary"] = some (.other .rawTokenEscapeBlocked) ∧
    sourceAfterBind [some "x"] [] (.other .rawTokenEscapeBlocked) =
      .passThrough .rawTokenEscapeBlocked := by
  exact ⟨by simp [sourceEvalReturn, evalReturn_snapshot_exact],
    sourceAfterBind_other_is_unchanged [some "x"] [] .rawTokenEscapeBlocked⟩

private theorem mismatched_width_is_validation_rejection :
    checkedAfterBind [some "x"] [] (.many [.atom "first", .atom "second"]) =
      .validationRejected := by
  simp [checkedAfterBind, validateSuccessfulResult, returnValidation_snapshot_exact,
    bindValidation_snapshot_exact, validWidth, uniqueNames, coreNames, List.length]

private theorem mismatched_width_after_validation_is_execution_error :
    sourceAfterBind [some "x"] [] (.many [.atom "first", .atom "second"]) =
      .bindingArityFailure := by
  rw [sourceAfterBind_many_routes_to_bind_results]
  rfl

private theorem duplicate_names_are_rejected_before_execution :
    checkedAfterBind [some "x", some "x"] [] (.many [.atom "first", .atom "second"]) =
      .validationRejected := by
  simp [checkedAfterBind, validateSuccessfulResult, returnValidation_snapshot_exact,
    bindValidation_snapshot_exact, validWidth, uniqueNames, coreNames, List.length]

private theorem evaluator_does_not_repeat_duplicate_validation :
    sourceAfterBind [some "x", some "x"] [] (.many [.atom "first", .atom "second"]) =
      .continueBody [("x", .atom "second"), ("x", .atom "first")] := by
  rw [sourceAfterBind_many_routes_to_bind_results]
  rfl

private theorem non_success_result_is_passed_through :
    checkedAfterBind [some "x"] [] (.other .error) =
      .executed (.passThrough .error) := by
  simp [checkedAfterBind, validateSuccessfulResult, returnValidation_snapshot_exact,
    bindValidation_snapshot_exact, sourceAfterBind_other_is_unchanged]

end LynxTest.ShenCoreValueAritySource
