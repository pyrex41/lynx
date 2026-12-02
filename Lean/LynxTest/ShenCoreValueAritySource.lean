module

import Lynx.Shen.CoreValueArity
import LynxTest.ShenCoreValueArity
import all Lynx.Shen.CoreValueArity

/-! These immutable clause files are audited against the live definitions in
`control.shen` and `runtime.shen` by
`Shen/tests/test_core_value_arity_source.py`. This module proves that the
extracted clause text matches the restricted interpreter below. The audit
includes one-token source mutations to ensure changes to the live clauses are
detected. -/

namespace LynxTest.ShenCoreValueAritySource

open Lynx Lynx.Shen.CoreValueArity

private def evalReturnSource : String :=
  include_str "../../Shen/shen/core_value_arity_eval_return.shen"
private def bindResultsSource : String :=
  include_str "../../Shen/shen/core_value_arity_bind_results.shen"
private def bindValueSource : String :=
  include_str "../../Shen/shen/core_value_arity_bind_value.shen"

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

private theorem evalReturn_snapshot_exact : evalReturnSource = evalReturnClause := by
  decide +kernel

private theorem bindResults_snapshot_exact : bindResultsSource = bindResultsClause := by
  decide +kernel

private theorem bindValue_snapshot_exact : bindValueSource = bindValueClause := by
  decide +kernel

/-- Restricted interpretation of `sc.eval-return` on ordinary terms. The
source check rejects a changed clause before this interpretation can run. -/
private noncomputable def sourceEvalReturn (values : List Term) : Option ShenReturn :=
  if evalReturnSource = evalReturnClause then some (evalReturn values) else none

/-- Restricted interpreter for the checked source binding loop. Raw slot
arity and duplicate names are validated before the recursive environment
updates. -/
private def sourceBindResults (binders : List CoreBinder) (values : List Term)
    (env : List (String × Term)) : Option (List (String × Term)) :=
  if bindResultsSource = bindResultsClause && bindValueSource = bindValueClause then
    bindCoreChecked binders values env
  else none

/-- The two `sr.after-bind` patterns feed the singleton or plural vector to
the same `sc.bind-results` clause. -/
private def sourceAfterBind (binders : List CoreBinder) (returned : ShenReturn)
    (env : List (String × Term)) : Option (List (String × Term)) :=
  match returned with
  | .one value => sourceBindResults binders [value] env
  | .many values => sourceBindResults binders values env

private noncomputable def sourceReturnBind (binders : List CoreBinder)
    (values : List Term) (env : List (String × Term)) :
    Option (List (String × Term)) := do
  let returned ← sourceEvalReturn values
  sourceAfterBind binders returned env

private theorem sourceReturnBind_is_model (binders : List CoreBinder)
    (values : List Term) (env : List (String × Term)) :
    sourceReturnBind binders values env = bindCoreChecked binders values env := by
  calc
    sourceReturnBind binders values env = afterReturnBind binders values env := by
      cases values with
      | nil => simp [sourceReturnBind, sourceEvalReturn, sourceAfterBind,
          sourceBindResults, evalReturn_snapshot_exact, bindResults_snapshot_exact,
          bindValue_snapshot_exact, afterReturnBind, evalReturn]
      | cons value rest => cases rest with
        | nil => simp [sourceReturnBind, sourceEvalReturn, sourceAfterBind,
            sourceBindResults, evalReturn_snapshot_exact, bindResults_snapshot_exact,
            bindValue_snapshot_exact, afterReturnBind, evalReturn]
        | cons next more => simp [sourceReturnBind, sourceEvalReturn, sourceAfterBind,
            sourceBindResults, evalReturn_snapshot_exact, bindResults_snapshot_exact,
            bindValue_snapshot_exact, afterReturnBind, evalReturn]
    _ = bindCoreChecked binders values env := afterReturnBind_agrees binders values env

private theorem sourceReturnBind_has_exact_order :
    sourceReturnBind [some "x", none, some "z"]
        [.atom "first", .atom "ignored", .atom "third"] [("outer", .atom "old")] =
      some [("z", .atom "third"), ("x", .atom "first"), ("outer", .atom "old")] := by
  rw [sourceReturnBind_is_model]
  rfl

end LynxTest.ShenCoreValueAritySource
