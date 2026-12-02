module

public import Lean.Data.Json

/-! A kernel-computable structural guard for the higher-order fixture's
normalized JSON AST. It checks the exact function/callback/contract nodes used
by the checked source bridge. This is not a general decoder for arbitrary
alpha-renamed or span-varied translation files. -/
namespace Lynx.Shen.ApplyMapListJson

open Lean

@[expose] public def field (j : Json) (key : String) : Option Json :=
  (j.getObjVal? key).toOption

@[expose] public def item (j : Json) (index : Nat) : Option Json := do
  let values ← j.getArr?.toOption
  values[index]?

@[expose] public def arraySizeIs (j : Json) (size : Nat) : Bool :=
  match j.getArr?.toOption with
  | some values => values.size == size
  | none => false

@[expose] public def stringIs (j : Json) (key expected : String) : Bool :=
  match field j key with
  | some (.str value) => value == expected
  | _ => false

@[expose] public def natIs (j : Json) (key : String) (expected : Nat) : Bool :=
  (j.getObjValAs? Nat key).toOption == some expected

@[expose] public def boolIs (j : Json) (key : String) (expected : Bool) : Bool :=
  match field j key with
  | some (.bool value) => value == expected
  | _ => false

@[expose] public def kindIs (j : Json) (kind : String) : Bool := stringIs j "kind" kind

@[expose] public def jsonStringIs (j : Json) (expected : String) : Bool :=
  match j with
  | .str value => value == expected
  | _ => false

@[expose] public def onlyKeys (j : Json) (allowed : List String) : Bool :=
  match j.getObj? with
  | .ok fields =>
      let entries := fields.toList
      entries.length == allowed.length && entries.all (fun entry => allowed.contains entry.1)
  | .error _ => false

/-- Exact normalized map/2 shape relevant to the generated evaluator: its
metadata, clause order, nil and cons clauses, dynamic callback call, and
recursive local call. -/
@[expose] public def mapDiag (request : Json) : Array Bool := Id.run do
  let some files := field request "files" | return #[]
  let some file := item files 0 | return #[]
  let some imports := field file "imports" | return #[]
  let some contents := field file "contents" | return #[]
  let some mapDef := item contents 0 | return #[]
  let some body := field mapDef "body" | return #[]
  let some parameters := field mapDef "params" | return #[]
  let some firstParam := item parameters 0 | return #[]
  let some callbackParam := item parameters 1 | return #[]
  let some expressions := field body "expressions" | return #[]
  let some cases := field body "cases" | return #[]
  let some nilClause := item cases 0 | return #[]
  let some consClause := item cases 1 | return #[]
  let some nilPatterns := field nilClause "patterns" | return #[]
  let some nilPattern := item nilPatterns 0 | return #[]
  let some consPatterns := field consClause "patterns" | return #[]
  let some consPattern := item consPatterns 0 | return #[]
  let some patternHead := field consPattern "head" | return #[]
  let some patternTail := field consPattern "tail" | return #[]
  let some nilBody := field nilClause "body" | return #[]
  let some nilValues := field nilBody "values" | return #[]
  let some nilValue := item nilValues 0 | return #[]
  let some consBody := field consClause "body" | return #[]
  let some callbackBind := field consBody "computation" | return #[]
  let some dynamicArgs := field callbackBind "args" | return #[]
  let some dynamicArg := item dynamicArgs 0 | return #[]
  let some callback := field callbackBind "function" | return #[]
  let some callbackBindVars := field consBody "vars" | return #[]
  let some callbackBinder := item callbackBindVars 0 | return #[]
  let some recursiveBind := field consBody "body" | return #[]
  let some recursiveBindVars := field recursiveBind "vars" | return #[]
  let some recursiveBinder := item recursiveBindVars 0 | return #[]
  let some recursiveCall := field recursiveBind "computation" | return #[]
  let some recursiveArgs := field recursiveCall "args" | return #[]
  let some recursiveTail := item recursiveArgs 0 | return #[]
  let some recursiveCallback := item recursiveArgs 1 | return #[]
  let some recursiveBody := field recursiveBind "body" | return #[]
  let some returnedValues := field recursiveBody "values" | return #[]
  let some returnedValue := item returnedValues 0 | return #[]
  let some returnedHead := field returnedValue "head" | return #[]
  let some returnedTail := field returnedValue "tail" | return #[]
  let some nilClausePatterns := field nilClause "patterns" | return #[]
  let some nilBodyValues := field nilBody "values" | return #[]
  let some callbackArgs := field callbackBind "args" | return #[]
  let some recursiveBodyValues := field recursiveBody "values" | return #[]
  let some fallbackClause := item cases 2 | return #[]
  let some fallbackBody := field fallbackClause "body" | return #[]
  let some fallbackReason := field fallbackBody "reason" | return #[]
  let some fallbackPatterns := field fallbackClause "patterns" | return #[]
  let some fallbackPattern := item fallbackPatterns 0 | return #[]
  let some firstExpr := item expressions 0 | return #[]
  return #[
    onlyKeys request ["files", "version"] && stringIs request "version" "1.0" &&
    onlyKeys file ["contents", "dispatcher_purity", "file", "imports", "module"] && arraySizeIs contents 6 &&
    arraySizeIs imports 2 && jsonStringIs (item imports 0 |>.getD Json.null) "Erlang.erlang" &&
    jsonStringIs (item imports 1 |>.getD Json.null) "Erlang.lists" && stringIs file "module" "Erlang.higher_order" && stringIs file "dispatcher_purity" "apply" && stringIs mapDef "kind" "def" && stringIs mapDef "name" "map" && stringIs mapDef "purity" "pure" && boolIs mapDef "dispatches" true,
    onlyKeys mapDef ["body", "dispatches", "kind", "name", "params", "purity", "span"] && onlyKeys body ["cases", "expressions", "kind", "span"] && kindIs body "match" && arraySizeIs parameters 2 && kindIs firstParam "var" && natIs firstParam "name" 0 && kindIs callbackParam "var" && stringIs callbackParam "name" "_F" && arraySizeIs cases 3 && onlyKeys firstExpr ["kind", "name", "span"] && kindIs firstExpr "var" && natIs firstExpr "name" 0,
    onlyKeys nilClause ["body", "patterns", "span"] && onlyKeys consClause ["body", "patterns", "span"] && arraySizeIs nilClausePatterns 1 && onlyKeys nilBody ["kind", "span", "values"] && arraySizeIs nilBodyValues 1 && onlyKeys nilPattern ["kind", "span"] && kindIs nilPattern "nil" && kindIs nilBody "return" && kindIs nilValue "nil" && arraySizeIs consPatterns 1 && onlyKeys consPattern ["head", "kind", "span", "tail"] && kindIs patternHead "var" && stringIs patternHead "name" "Head" && kindIs patternTail "var" && stringIs patternTail "name" "Tail" && kindIs consPattern "cons",
    kindIs consBody "bind" && arraySizeIs callbackArgs 1 && onlyKeys consBody ["body", "computation", "kind", "span", "vars"] && onlyKeys callbackBind ["args", "function", "kind", "span"] && arraySizeIs callbackBindVars 1 && kindIs callbackBinder "var" && natIs callbackBinder "name" 3 && kindIs callbackBind "fun_call" && kindIs callback "var" && stringIs callback "name" "_F" && arraySizeIs dynamicArgs 1 && kindIs dynamicArg "var" && stringIs dynamicArg "name" "Head",
    kindIs recursiveBind "bind" && arraySizeIs recursiveBindVars 1 && kindIs recursiveBinder "var" && natIs recursiveBinder "name" 2 && onlyKeys recursiveBind ["body", "computation", "kind", "span", "vars"] && onlyKeys recursiveCall ["args", "kind", "name", "span"] && kindIs recursiveCall "local_call" && stringIs recursiveCall "name" "map" && arraySizeIs recursiveArgs 2 && kindIs recursiveTail "var" && stringIs recursiveTail "name" "Tail" && kindIs recursiveCallback "var" && stringIs recursiveCallback "name" "_F",
    onlyKeys recursiveBody ["kind", "span", "values"] && kindIs recursiveBody "return" && arraySizeIs returnedValues 1 && arraySizeIs recursiveBodyValues 1 && onlyKeys returnedValue ["head", "kind", "span", "tail"] && kindIs returnedValue "cons" && kindIs returnedHead "var" && natIs returnedHead "name" 3 && kindIs returnedTail "var" && natIs returnedTail "name" 2 && onlyKeys fallbackClause ["body", "patterns", "span"] && onlyKeys fallbackPattern ["kind", "name", "span"] && kindIs fallbackPattern "var" && natIs fallbackPattern "name" 5 && onlyKeys fallbackBody ["class", "kind", "reason", "span"] && kindIs fallbackBody "raise" && stringIs fallbackBody "class" "error" && kindIs fallbackReason "atom" && stringIs fallbackReason "value" "function_clause"
  ]


@[expose] public def mapShape (request : Json) : Bool :=
  let checks := mapDiag request
  checks.size == 6 && checks.all id

/-- The contract nodes fix the callback table membership in `requires` and
map/is_list dispatch in `ensures`. -/
@[expose] public def contractsDiag (request : Json) : Array Bool := Id.run do
  let some files := field request "files" | return #[]
  let some file := item files 0 | return #[]
  let some contents := field file "contents" | return #[]
  let some requires := item contents 4 | return #[]
  let some ensures := item contents 5 | return #[]
  let some identityDef := item contents 2 | return #[]
  let some wrapDef := item contents 3 | return #[]
  let some reqBody := field requires "body" | return #[]
  let some left := field reqBody "left" | return #[]
  let some leftArgs := field left "args" | return #[]
  let some right := field reqBody "right" | return #[]
  let some firstBind := field right "computation" | return #[]
  let some firstBindVars := field right "vars" | return #[]
  let some firstBindVar := item firstBindVars 0 | return #[]
  let some firstValues := field firstBind "values" | return #[]
  let some firstFunction := item firstValues 0 | return #[]
  let some secondBind := field right "body" | return #[]
  let some secondBindVars := field secondBind "vars" | return #[]
  let some secondBindVar := item secondBindVars 0 | return #[]
  let some secondComputation := field secondBind "computation" | return #[]
  let some secondValues := field secondComputation "values" | return #[]
  let some secondFunction := item secondValues 0 | return #[]
  let some secondBody := field secondBind "body" | return #[]
  let memberCall := secondBody
  let some memberArgs := field memberCall "args" | return #[]
  let some ensureBody := field ensures "body" | return #[]
  let some mapCall := field ensureBody "computation" | return #[]
  let some ensureInner := field ensureBody "body" | return #[]
  let isListCall := ensureInner
  let candidates := memberArgs
  let some memberCallback := item memberArgs 0 | return #[]
  let some properArg := item leftArgs 0 | return #[]
  let some memberList := item memberArgs 1 | return #[]
  let some listHead := field memberList "head" | return #[]
  let some listTail := field memberList "tail" | return #[]
  let some secondList := field listTail "head" | return #[]
  let some secondListTail := field listTail "tail" | return #[]
  let some identityParams := field identityDef "params" | return #[]
  let some identityParam := item identityParams 0 | return #[]
  let some wrapParams := field wrapDef "params" | return #[]
  let some wrapParam := item wrapParams 0 | return #[]
  let some identityBody := field identityDef "body" | return #[]
  let some identityValues := field identityBody "values" | return #[]
  let some identityValue := item identityValues 0 | return #[]
  let some wrapBody := field wrapDef "body" | return #[]
  let some wrapValues := field wrapBody "values" | return #[]
  let some wrapValue := item wrapValues 0 | return #[]
  let some wrapElements := field wrapValue "elements" | return #[]
  let some wrapElement := item wrapElements 0 | return #[]
  let some ensureArgs := field mapCall "args" | return #[]
  let some ensureVars := field ensureBody "vars" | return #[]
  let some ensureVar := item ensureVars 0 | return #[]
  let some mapArg0 := item ensureArgs 0 | return #[]
  let some mapArg1 := item ensureArgs 1 | return #[]
  let some isListArgs := field isListCall "args" | return #[]
  let some isListArg := item isListArgs 0 | return #[]
  return #[
    onlyKeys requires ["body", "kind", "name", "params", "purity", "span"] && onlyKeys reqBody ["kind", "left", "right", "span"] && onlyKeys left ["args", "kind", "name", "span"] && onlyKeys right ["body", "computation", "kind", "span", "vars"] && stringIs requires "name" "map_returns_list_requires" && stringIs requires "purity" "pure" && kindIs reqBody "andalso" && kindIs left "local_call" && stringIs left "name" "proper_list" && arraySizeIs leftArgs 1 && kindIs properArg "var" && natIs properArg "name" 0 && kindIs right "bind" && kindIs firstBind "return",
    onlyKeys firstBind ["kind", "span", "values"] && onlyKeys secondComputation ["kind", "span", "values"] &&
    onlyKeys firstFunction ["arity", "captures", "external", "kind", "module", "name", "span"] &&
    onlyKeys secondFunction ["arity", "captures", "external", "kind", "module", "name", "span"] &&
    arraySizeIs firstBindVars 1 && kindIs firstBindVar "var" && natIs firstBindVar "name" 8 && kindIs firstFunction "function" && stringIs firstFunction "name" "-map_returns_list_requires/2-fun-1-" && kindIs secondBind "bind" && arraySizeIs secondBindVars 1 && kindIs secondBindVar "var" && natIs secondBindVar "name" 5 && kindIs secondFunction "function" && stringIs secondFunction "name" "-map_returns_list_requires/2-fun-0-",
    kindIs memberCall "remote_call" && stringIs memberCall "module" "Erlang.lists" && stringIs memberCall "name" "member" && stringIs memberCall "purity" "pure" && arraySizeIs candidates 2 && kindIs memberCallback "var" && natIs memberCallback "name" 1 && onlyKeys memberList ["head", "kind", "span", "tail"] && onlyKeys listTail ["head", "kind", "span", "tail"] && kindIs memberList "cons" && kindIs listHead "var" && natIs listHead "name" 8 && kindIs listTail "cons" && kindIs secondList "var" && natIs secondList "name" 5 && kindIs secondListTail "nil" && stringIs firstFunction "module" "higher_order" && stringIs firstFunction "name" "-map_returns_list_requires/2-fun-1-" && natIs firstFunction "arity" 1 && boolIs firstFunction "external" false && arraySizeIs (field firstFunction "captures" |>.getD Json.null) 0 && stringIs secondFunction "module" "higher_order" && stringIs secondFunction "name" "-map_returns_list_requires/2-fun-0-" && natIs secondFunction "arity" 1 && boolIs secondFunction "external" false && arraySizeIs (field secondFunction "captures" |>.getD Json.null) 0,
    onlyKeys identityDef ["body", "kind", "name", "params", "purity", "span"] && onlyKeys wrapDef ["body", "kind", "name", "params", "purity", "span"] && kindIs identityDef "def" && stringIs identityDef "purity" "pure" && stringIs identityDef "name" "-map_returns_list_requires/2-fun-1-" &&
    arraySizeIs identityParams 1 && kindIs identityParam "var" && natIs identityParam "name" 6 && onlyKeys identityBody ["kind", "span", "values"] && kindIs identityBody "return" && arraySizeIs identityValues 1 && kindIs identityValue "var" && natIs identityValue "name" 6 && kindIs wrapDef "def" && stringIs wrapDef "purity" "pure" && stringIs wrapDef "name" "-map_returns_list_requires/2-fun-0-" && arraySizeIs wrapParams 1 && kindIs wrapParam "var" && natIs wrapParam "name" 3 && onlyKeys wrapBody ["kind", "span", "values"] && kindIs wrapBody "return" && arraySizeIs wrapValues 1 && kindIs wrapValue "tuple" && onlyKeys wrapValue ["elements", "kind", "span"] && arraySizeIs wrapElements 1 && kindIs wrapElement "var" && natIs wrapElement "name" 3,
    onlyKeys ensures ["body", "dispatches", "kind", "name", "params", "purity", "span"] && boolIs ensures "dispatches" true && stringIs ensures "purity" "pure" && stringIs ensures "name" "map_returns_list_ensures",
    onlyKeys reqBody ["kind", "left", "right", "span"],
    onlyKeys memberCall ["args", "kind", "module", "name", "purity", "span"] && onlyKeys memberList ["head", "kind", "span", "tail"] && onlyKeys listTail ["head", "kind", "span", "tail"],
    onlyKeys ensureBody ["body", "computation", "kind", "span", "vars"] && onlyKeys mapCall ["args", "kind", "name", "span"],
    kindIs ensureBody "bind" && kindIs mapCall "local_call" && stringIs mapCall "name" "map" && kindIs isListCall "remote_call",
    stringIs isListCall "module" "Erlang.erlang" && stringIs isListCall "name" "is_list" && stringIs isListCall "purity" "pure" && arraySizeIs ensureArgs 2 && kindIs mapArg0 "var" && natIs mapArg0 "name" 0 && kindIs mapArg1 "var" && natIs mapArg1 "name" 1 && arraySizeIs ensureVars 1 && kindIs ensureVar "var" && natIs ensureVar "name" 2 && arraySizeIs isListArgs 1 && kindIs isListArg "var" && natIs isListArg "name" 2
  ]

@[expose] public def contractsShape (request : Json) : Bool :=
  let checks := contractsDiag request
  checks.size == 10 && checks.all id

@[expose] public def tableShape (request : Json) : Bool := Id.run do
  let some files := field request "files" | return false
  let some file := item files 1 | return false
  let some imports := field file "imports" | return false
  let some contents := field file "contents" | return false
  let some table := item contents 0 | return false
  let some entries := field table "entries" | return false
  let some identity := item entries 0 | return false
  let some wrap := item entries 1 | return false
  let some identityArgs := field identity "args" | return false
  let some identityArg := item identityArgs 0 | return false
  let some wrapArgs := field wrap "args" | return false
  let some wrapArg := item wrapArgs 0 | return false
  let some identityBody := field identity "body" | return false
  let some wrapBody := field wrap "body" | return false
  let some identityBodyArgs := field identityBody "args" | return false
  let some identityBodyArg := item identityBodyArgs 0 | return false
  let some wrapBodyArgs := field wrapBody "args" | return false
  let some wrapBodyArg := item wrapBodyArgs 0 | return false
  return arraySizeIs files 3 && onlyKeys file ["contents", "file", "imports", "module"] &&
    arraySizeIs imports 1 && jsonStringIs (item imports 0 |>.getD Json.null) "Erlang.higher_order" &&
    stringIs file "module" "Erlang.program" &&
    onlyKeys table ["entries", "kind", "name", "span"] &&
    kindIs table "fun_table" && stringIs table "name" "fun_table" && arraySizeIs contents 1 &&
    arraySizeIs entries 2 &&
    onlyKeys identity ["args", "body", "captures", "module", "name", "purity", "span"] &&
    onlyKeys wrap ["args", "body", "captures", "module", "name", "purity", "span"] &&
    stringIs identity "module" "higher_order" && stringIs identity "name" "-map_returns_list_requires/2-fun-0-" && stringIs identity "purity" "pure" &&
    stringIs wrap "module" "higher_order" && stringIs wrap "name" "-map_returns_list_requires/2-fun-1-" && stringIs wrap "purity" "pure" &&
    arraySizeIs (field identity "captures" |>.getD Json.null) 0 && arraySizeIs (field wrap "captures" |>.getD Json.null) 0 &&
    arraySizeIs identityArgs 1 && onlyKeys identityArg ["kind", "name", "span"] && kindIs identityArg "var" && stringIs identityArg "name" "arg1" &&
    arraySizeIs wrapArgs 1 && onlyKeys wrapArg ["kind", "name", "span"] && kindIs wrapArg "var" && stringIs wrapArg "name" "arg1" &&
    onlyKeys identityBody ["args", "kind", "module", "name", "purity", "span"] &&
    onlyKeys wrapBody ["args", "kind", "module", "name", "purity", "span"] &&
    kindIs identityBody "remote_call" && stringIs identityBody "module" "Erlang.higher_order" && stringIs identityBody "name" "-map_returns_list_requires/2-fun-0-" && stringIs identityBody "purity" "pure" &&
    kindIs wrapBody "remote_call" && stringIs wrapBody "module" "Erlang.higher_order" && stringIs wrapBody "name" "-map_returns_list_requires/2-fun-1-" && stringIs wrapBody "purity" "pure" &&
    arraySizeIs identityBodyArgs 1 && kindIs identityBodyArg "var" && stringIs identityBodyArg "name" "arg1" &&
    arraySizeIs wrapBodyArgs 1 && kindIs wrapBodyArg "var" && stringIs wrapBodyArg "name" "arg1"

@[expose] public def lawDiag (request : Json) : Array Bool := Id.run do
  let some files := field request "files" | return #[]
  let some file := item files 2 | return #[]
  let some imports := field file "imports" | return #[]
  let some contents := field file "contents" | return #[]
  let some law := item contents 0 | return #[]
  let some requires := field law "requires" | return #[]
  let some ensures := field law "ensures" | return #[]
  let some params := field law "params" | return #[]
  let some listParam := item params 0 | return #[]
  let some callbackParam := item params 1 | return #[]
  return #[
    onlyKeys file ["contents", "dispatcher_purity", "file", "imports", "module"] && stringIs file "dispatcher_purity" "apply" && arraySizeIs imports 2 && jsonStringIs (item imports 0 |>.getD Json.null) "Erlang.higher_order" && jsonStringIs (item imports 1 |>.getD Json.null) "Erlang.program" && stringIs file "module" "Erlang.higher_order.laws" && arraySizeIs contents 1,
    onlyKeys law ["ensures", "kind", "name", "params", "proof", "requires", "span", "table"] && kindIs law "theorem" && stringIs law "name" "map_returns_list" && stringIs law "table" "Erlang.program.fun_table" && arraySizeIs params 2 && jsonStringIs listParam "list" && jsonStringIs callbackParam "callback",
    stringIs requires "name" "map_returns_list_requires" && stringIs requires "purity" "pure" && stringIs ensures "name" "map_returns_list_ensures" && stringIs ensures "purity" "pure" && boolIs ensures "dispatches" true
  ]

@[expose] public def lawShape (request : Json) : Bool :=
  let checks := lawDiag request
  checks.size == 3 && checks.all id
/-- Captured higher-order source AST acceptance. -/
@[expose] public def decode (request : Json) : Option Unit :=
  if mapShape request && contractsShape request && tableShape request && lawShape request then some () else none

/-- Acceptance entails that the map and contract validators both succeeded. -/
public theorem decode_checked_shape {request : Json}
    (accepted : decode request = some ()) : mapShape request = true ∧ contractsShape request = true ∧ tableShape request = true ∧ lawShape request = true := by
  unfold decode at accepted
  split at accepted
  · simp_all
  · simp at accepted

end Lynx.Shen.ApplyMapListJson
