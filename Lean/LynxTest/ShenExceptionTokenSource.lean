module

import Init

set_option maxRecDepth 10000

namespace LynxTest.ShenExceptionTokenSource

private def source0 : String :=
  include_str "../../Shen/shen/exception_token_try_validation.shen"
private def expected0 : String := "  \"try\" Node Env Files Module ->\n    (let F (sr.fields! Node [\"kind\" \"vars\" \"computation\" \"body\" \"handler\" \"exception_vars\" \"span\"])\n         Variables (sr.array (sr.get Node \"vars\"))\n         Vars (sc.result-binders Variables)\n         EV (sr.array (sr.get Node \"exception_vars\"))\n         Arity (sr.require (or (= (length EV) 2) (= (length EV) 3))\n                           \"try requires class/reason and optional raw exception\")\n         EVBinders (sr.binders EV)\n         UniqueAll (sr.require (sr.unique? (append Vars EVBinders))\n                               \"duplicate or overlapping try binders\")\n      (and (sc.comp! (sr.get Node \"computation\") (sc.with-width (length Variables) Env) Files Module)\n           (sc.comp! (sr.get Node \"body\") (append Vars Env) Files Module)\n           (sc.comp! (sr.get Node \"handler\") (append (sc.handler-env EV Env) Env) Files Module)))\n"
private theorem snapshot0 : source0 = expected0 := by
  decide +kernel

private def source1 : String :=
  include_str "../../Shen/shen/exception_token_raise_dynamic_validation.shen"
private def expected1 : String := "  \"raise_dynamic\" Node Env _ _ ->\n    (let F (sr.fields! Node [\"kind\" \"class\" \"reason\" \"exception\" \"span\"])\n      (and (sc.value! (sr.get Node \"class\") Env)\n        (and (sc.value! (sr.get Node \"reason\") Env)\n             (sc.exception! (sr.get Node \"exception\") Env))))\n"
private theorem snapshot1 : source1 = expected1 := by
  decide +kernel

private def source2 : String :=
  include_str "../../Shen/shen/exception_token_stacktrace_validation.shen"
private def expected2 : String := "  \"stacktrace\" Node Env _ _ ->\n    (let F (sr.fields! Node [\"kind\" \"exception\" \"span\"])\n      (sc.exception! (sr.get Node \"exception\") Env))\n"
private theorem snapshot2 : source2 = expected2 := by
  decide +kernel

private def source3 : String :=
  include_str "../../Shen/shen/exception_token_reraise_validation.shen"
private def expected3 : String := "  \"reraise\" Node Env _ _ ->\n    (let F (sr.fields! Node [\"kind\" \"exception\" \"reason\" \"span\"])\n      (and (sc.exception! (sr.get Node \"exception\") Env)\n           (sc.value! (sr.get Node \"reason\") Env)))\n"
private theorem snapshot3 : source3 = expected3 := by
  decide +kernel

private def source4 : String :=
  include_str "../../Shen/shen/exception_token_exception_check.shen"
private def expected4 : String := "(define sc.exception!\n  Node Env ->\n    (let Id (sr.binder Node)\n      (sr.require (sc.token-bound? Id Env)\n                  \"raw exception token is not in scope\")))\n"
private theorem snapshot4 : source4 = expected4 := by
  decide +kernel

private def source5 : String :=
  include_str "../../Shen/shen/exception_token_token_bound.shen"
private def expected5 : String := "(define sc.token-bound?\n  _ [] -> false\n  Id [Id | _] -> false\n  Id [[Id [sc-exception-token]] | _] -> true\n  Id [_ | More] -> (sc.token-bound? Id More))\n"
private theorem snapshot5 : source5 = expected5 := by
  decide +kernel

private def source6 : String :=
  include_str "../../Shen/shen/exception_token_handler_env.shen"
private def expected6 : String := "(define sc.handler-env\n  [Class Reason Token] _ ->\n    [(sr.binder Class)\n     (sr.binder Reason)\n     [(sr.binder Token) [sc-exception-token]]]\n  [Class Reason] _ -> [(sr.binder Class) (sr.binder Reason)])\n"
private theorem snapshot6 : source6 = expected6 := by
  decide +kernel

private def source7 : String :=
  include_str "../../Shen/shen/exception_token_after_try.shen"
private def expected7 : String := "(define sc.after-try\n  [ok V] Node Env Files Module Context Fuel ->\n    (sc.eval (sr.get Node \"body\")\n      (sc.bind-results (sr.array (sr.get Node \"vars\")) [V] Env)\n      Files Module Context Fuel)\n  [values Values] Node Env Files Module Context Fuel ->\n    (sc.eval (sr.get Node \"body\")\n      (sc.bind-results (sr.array (sr.get Node \"vars\")) Values Env)\n      Files Module Context Fuel)\n  [error Class Reason] Node Env Files Module Context Fuel ->\n    (let EV (sr.array (sr.get Node \"exception_vars\"))\n         C [ev-atom Class]\n         R Reason\n         E [ev-exception Class Reason]\n         Bindings (if (= (length EV) 3)\n           [[(sr.binder (hd EV)) C]\n            [(sr.binder (hd (tl EV))) R]\n            [(sr.binder (hd (tl (tl EV)))) E]]\n           [[(sr.binder (hd EV)) C] [(sr.binder (hd (tl EV))) R]])\n      (sc.eval (sr.get Node \"handler\")\n        (append Bindings Env)\n        Files Module Context Fuel))\n  R _ _ _ _ _ _ -> R)\n"
private theorem snapshot7 : source7 = expected7 := by
  decide +kernel

private def source8 : String :=
  include_str "../../Shen/shen/exception_token_eval_return.shen"
private def expected8 : String := "(define sc.eval-return\n  [Value] -> (if (sc.has-exception-token? Value) [blocked \"raw exception token escaped\"] [ok Value])\n  Values -> (if (sc.values-have-token? Values) [blocked \"raw exception token escaped\"] [values Values]))\n"
private theorem snapshot8 : source8 = expected8 := by
  decide +kernel

private def source9 : String :=
  include_str "../../Shen/shen/exception_token_has_exception.shen"
private def expected9 : String := "(define sc.has-exception-token?\n  [ev-exception _ _] -> true\n  _ -> false)\n"
private theorem snapshot9 : source9 = expected9 := by
  decide +kernel

private def source10 : String :=
  include_str "../../Shen/shen/exception_token_values_have.shen"
private def expected10 : String := "(define sc.values-have-token?\n  [] -> false\n  [V | Vs] -> (or (sc.has-exception-token? V) (sc.values-have-token? Vs)))\n"
private theorem snapshot10 : source10 = expected10 := by
  decide +kernel

private def source11 : String :=
  include_str "../../Shen/shen/exception_token_value_kind.shen"
private def expected11 : String := "(define sc.value-kind!\n  \"var\" Node Env ->\n    (let Id (sr.binder Node)\n         Bound (sr.require (sr.term-bound? Id Env) \"unbound source variable or raw exception used as a term\")\n      true)\n  \"cons\" Node Env ->\n    (let F (sr.fields! Node [\"kind\" \"head\" \"tail\" \"span\"])\n      (and (sc.value! (sr.get Node \"head\") Env)\n           (sc.value! (sr.get Node \"tail\") Env)))\n  Kind Node Env -> (sr.value-kind! Kind Node Env))\n"
private theorem snapshot11 : source11 = expected11 := by
  decide +kernel

private def source12 : String :=
  include_str "../../Shen/shen/exception_token_values_validation.shen"
private def expected12 : String := "(define sc.values!\n  [] _ -> true\n  [N | Ns] Env -> (and (sc.value! N Env) (sc.values! Ns Env)))\n"
private theorem snapshot12 : source12 = expected12 := by
  decide +kernel

private def source13 : String :=
  include_str "../../Shen/shen/exception_token_stacktrace.shen"
private def expected13 : String := "(define sc.stacktrace\n  [ev-exception _ _] -> [ok [ev-nil]]\n  _ -> [blocked \"stacktrace requires a known exception token\"])\n"
private theorem snapshot13 : source13 = expected13 := by
  decide +kernel

private def source14 : String :=
  include_str "../../Shen/shen/exception_token_reraise.shen"
private def expected14 : String := "(define sc.reraise\n  [ev-exception Class _] Reason -> [error Class Reason]\n  _ _ -> [blocked \"reraise requires a known raw exception token\"])\n"
private theorem snapshot14 : source14 = expected14 := by
  decide +kernel

private def source15 : String :=
  include_str "../../Shen/shen/exception_token_raise_dynamic_eval.shen"
private def expected15 : String := "  \"raise_dynamic\" Node Env _ _ _ _ ->\n    (let Class (sr.eval-value (sr.get Node \"class\") Env)\n         Reason (sr.eval-value (sr.get Node \"reason\") Env)\n         Exception (sr.eval-value (sr.get Node \"exception\") Env)\n      (sc.dynamic-error Class Reason))\n"
private theorem snapshot15 : source15 = expected15 := by
  decide +kernel

private def source16 : String :=
  include_str "../../Shen/shen/exception_token_stacktrace_eval.shen"
private def expected16 : String := "  \"stacktrace\" Node Env _ _ _ _ ->\n    (sc.stacktrace (sr.eval-value (sr.get Node \"exception\") Env))\n"
private theorem snapshot16 : source16 = expected16 := by
  decide +kernel

private def source17 : String :=
  include_str "../../Shen/shen/exception_token_reraise_eval.shen"
private def expected17 : String := "  \"reraise\" Node Env _ _ _ _ ->\n    (sc.reraise (sr.eval-value (sr.get Node \"exception\") Env)\n                (sr.eval-value (sr.get Node \"reason\") Env))\n"
private theorem snapshot17 : source17 = expected17 := by
  decide +kernel

private def source18 : String :=
  include_str "../../Shen/shen/exception_token_term_bound.shen"
private def expected18 : String := "(define sr.term-bound?\n  _ [] -> false\n  Id [Id | _] -> true\n  Id [[Id [sc-exception-token]] | _] -> false\n  Id [_ | More] -> (sr.term-bound? Id More))\n"
private theorem snapshot18 : source18 = expected18 := by
  decide +kernel

theorem exact_source_snapshots :
    source0 = expected0 ∧
    source1 = expected1 ∧
    source2 = expected2 ∧
    source3 = expected3 ∧
    source4 = expected4 ∧
    source5 = expected5 ∧
    source6 = expected6 ∧
    source7 = expected7 ∧
    source8 = expected8 ∧
    source9 = expected9 ∧
    source10 = expected10 ∧
    source11 = expected11 ∧
    source12 = expected12 ∧
    source13 = expected13 ∧
    source14 = expected14 ∧
    source15 = expected15 ∧
    source16 = expected16 ∧
    source17 = expected17 ∧
    source18 = expected18 := by
  exact ⟨snapshot0, snapshot1, snapshot2, snapshot3, snapshot4, snapshot5, snapshot6, snapshot7, snapshot8, snapshot9, snapshot10, snapshot11, snapshot12, snapshot13, snapshot14, snapshot15, snapshot16, snapshot17, snapshot18⟩

/-! The token is an environment capability, not a `Term`. Keeping the two
binding kinds separate models the source's `sc.token-bound?` and
`sr.term-bound?` lookups, including nearest-binding shadowing. -/

inductive BindingKind where
  | ordinary
  | exceptionToken
  deriving DecidableEq, Repr

abbrev ScopedEnv := List (String × BindingKind)

private def lookupBinding (name : String) : ScopedEnv → Option BindingKind
  | [] => none
  | (bound, kind) :: rest => if name == bound then some kind else lookupBinding name rest

def tokenInScope (name : String) (env : ScopedEnv) : Bool :=
  lookupBinding name env == some .exceptionToken

def ordinaryTermInScope (name : String) (env : ScopedEnv) : Bool :=
  lookupBinding name env == some .ordinary

def exceptionVarsValid (resultVars exceptionVars : List String) : Bool :=
  (exceptionVars.length == 2 || exceptionVars.length == 3) &&
    ((resultVars ++ exceptionVars).eraseDups.length == resultVars.length + exceptionVars.length)

def handlerBindings (names : List String) : Option ScopedEnv :=
  match names with
  | [className, reasonName] => some [(reasonName, .ordinary), (className, .ordinary)]
  | [className, reasonName, tokenName] =>
      some [(tokenName, .exceptionToken), (reasonName, .ordinary), (className, .ordinary)]
  | _ => none

inductive SourceResult where
  | okTerm
  | values
  | error
  | blocked
  deriving DecidableEq, Repr

def returnTokenBoundary (containsTopLevelToken : Bool) (isPlural : Bool) : SourceResult :=
  if containsTopLevelToken then .blocked else if isPlural then .values else .okTerm

inductive ConsumerResult where
  | dynamicError
  | originalClassNewReason
  | nilStacktrace
  | blocked
  deriving DecidableEq, Repr

def consumeException (consumer : String) (isScopedToken : Bool) : ConsumerResult :=
  if !isScopedToken then .blocked else
    if consumer == "raise_dynamic" then .dynamicError else
    if consumer == "reraise" then .originalClassNewReason else
    if consumer == "stacktrace" then .nilStacktrace else .blocked

theorem two_exception_binders_validate :
    exceptionVarsValid [] ["class", "reason"] = true := by decide

theorem optional_raw_token_binder_validates :
    exceptionVarsValid [] ["class", "reason", "exception"] = true := by decide

theorem one_or_four_exception_binders_rejected :
    exceptionVarsValid [] ["class"] = false ∧
    exceptionVarsValid [] ["class", "reason", "token", "extra"] = false := by decide

theorem overlapping_result_and_exception_names_rejected :
    exceptionVarsValid ["x"] ["class", "x"] = false := by decide

theorem handler_token_is_scoped_capability :
    tokenInScope "e" ([("e", .exceptionToken)]) = true ∧
    ordinaryTermInScope "e" ([("e", .exceptionToken)]) = false := by decide

theorem ordinary_shadow_hides_token_from_capability_and_makes_term :
    tokenInScope "e" [("e", .ordinary), ("e", .exceptionToken)] = false ∧
    ordinaryTermInScope "e" [("e", .ordinary), ("e", .exceptionToken)] = true := by decide

theorem ordinary_outer_binding_does_not_create_token_capability :
    tokenInScope "e" [("outer", .ordinary)] = false := by decide

theorem absent_token_is_not_capability : tokenInScope "e" [] = false := by decide

theorem raw_token_return_is_blocked_for_both_shapes :
    returnTokenBoundary true false = .blocked ∧ returnTokenBoundary true true = .blocked := by decide

theorem ordinary_return_preserves_cardinality :
    returnTokenBoundary false false = .okTerm ∧ returnTokenBoundary false true = .values := by decide

theorem token_consumers_require_capability :
    consumeException "raise_dynamic" false = .blocked ∧
    consumeException "reraise" false = .blocked ∧
    consumeException "stacktrace" false = .blocked := by decide

theorem scoped_token_consumer_results :
    consumeException "raise_dynamic" true = .dynamicError ∧
    consumeException "reraise" true = .originalClassNewReason ∧
    consumeException "stacktrace" true = .nilStacktrace := by decide

end LynxTest.ShenExceptionTokenSource
