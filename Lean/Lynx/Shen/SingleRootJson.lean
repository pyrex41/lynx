module

public import Lean.Data.Json
public import Lynx.Shen.SingleRootStartup

/-! A narrow decoder from already-parsed JSON to the proved fragment. This is
not a proof of the separate Lynx Runner decoder, translator, or Shen. -/
namespace Lynx.Shen.SingleRootJson

open Lean Lynx.Concurrent
open Lynx.Shen.ConcurrentMachine Lynx.Shen.ConcurrentRefinement
open Lynx.Shen.SingleRootSimulation Lynx.Shen.SingleRootCore
open Lynx.Shen.SingleRootStartup Lynx.Shen.SingleRootVerdict

/-- Decode the restricted JSON shape and return only a verified lowering.
The field readers are local to keep them out of the public API. -/
@[expose] public def decode (request : Json) (moduleName functionName : String) :
    Option (Core × List Instruction) := Id.run do
  let member (j : Json) (key : String) : Option Json := (j.getObjVal? key).toOption
  let string (j : Json) (key : String) : Option String := member j key >>= fun x => x.getStr?.toOption
  let array (j : Json) (key : String) : Option (List Json) := do
    let value ← member j key
    pure (← value.getArr?.toOption).toList
  let only (j : Json) (allowed : List String) : Bool :=
    match j.getObj? with
    | .ok fields => fields.toArray.all fun entry => allowed.contains entry.1
    | .error _ => false
  let expect (condition : Bool) : Option Unit := if condition then some () else none
  let single (j : Json) (key : String) : Option Json := do
    let [value] ← array j key | none
    pure value
  let tag (j : Json) (kind : String) (allowed : List String) : Option Unit := do
    expect (only j ("kind" :: "span" :: allowed))
    expect ((← string j "kind") == kind)
  let atom (j : Json) : Option String := do
    tag j "atom" ["value"]
    string j "value"
  let varId (j : Json) : Option Nat := do
    tag j "var" ["name"]
    (← member j "name").getNat?.toOption
  let returnedAtom (j : Json) : Option String := do
    tag j "return" ["values"]
    atom (← single j "values")

  let body (j : Json) : Option Core := do
    tag j "bind" ["vars", "computation", "body"]
    let binder ← varId (← single j "vars")
    let self ← member j "computation"
    tag self "remote_call" ["module", "name", "purity", "args"]
    expect ((← string self "module") == "Erlang.erlang")
    expect ((← string self "name") == "self")
    expect ((← string self "purity") == "sequential")
    expect ((← array self "args").isEmpty)
    let next ← member j "body"
    tag next "bind" ["vars", "computation", "body"]
    tag (← single next "vars") "wildcard" []
    let send ← member next "computation"
    tag send "remote_call" ["module", "name", "purity", "args"]
    expect ((← string send "module") == "Erlang.erlang")
    expect ((← string send "name") == "send")
    expect ((← string send "purity") == "concurrent")
    let [target, payload] ← array send "args" | none
    let target ← varId target
    let message ← atom payload
    let receiveNode ← member next "body"
    tag receiveNode "receive" ["timeout", "message", "cases", "after"]
    expect ((← atom (← member receiveNode "timeout")) == "infinity")
    let _ ← varId (← member receiveNode "message")
    let clause ← single receiveNode "cases"
    expect (only clause ["span", "vars", "pattern", "guard", "body"])
    expect ((← array clause "vars").isEmpty)
    let pattern ← atom (← member clause "pattern")
    expect ((← returnedAtom (← member clause "guard")) == "true")
    let result ← returnedAtom (← member clause "body")
    expect ((← returnedAtom (← member receiveNode "after")) == "true")
    pure (.bind (.var binder) (.remote "Erlang.erlang" "self" [])
      (.bind .wildcard (.remote "Erlang.erlang" "send" [.var target, .atom message])
        (.receive (.atom "infinity") (.atom pattern) (.ret (.atom "true"))
          (.ret (.atom result)) (.ret (.atom "true")))))

  let definition (request : Json) (moduleName functionName : String) : Option Core := do
    expect (only request ["version", "files"])
    expect ((← string request "version") == "1.0")
    let file ← single request "files"
    expect (only file ["module", "file", "imports", "contents"])
    expect ((← string file "module") == moduleName)
    let _ ← string file "file"
    let importNode ← single file "imports"
    expect (importNode.getStr?.toOption == some "Erlang.erlang")
    let defn ← single file "contents"
    tag defn "def" ["name", "params", "purity", "body"]
    expect ((← string defn "name") == functionName)
    expect ((← string defn "purity") == "concurrent")
    expect ((← array defn "params").isEmpty)
    body (← member defn "body")


  let candidate := definition request moduleName functionName
  pure (candidate.bind fun core => (lower core).map fun code => (core, code))

private theorem pair_lower (candidate : Option Core) {core code}
    (decoded : candidate.bind (fun core => (lower core).map fun code => (core, code)) = some (core, code)) :
    lower core = some code := by
  cases h : candidate with
  | none => simp [h] at decoded
  | some result =>
    cases lowerResult : lower result with
    | none => simp [h, lowerResult] at decoded
    | some lowered =>
      simp [h, lowerResult] at decoded
      obtain ⟨rfl, rfl⟩ := decoded
      exact lowerResult

public theorem decode_lower {request moduleName functionName core code}
    (decoded : decode request moduleName functionName = some (core, code)) : lower core = some code := by
  unfold decode at decoded
  exact pair_lower _ decoded

/-- A checked verdict transfers to a denotation of decoded Core. The caller
must establish that this denotation corresponds to the source program. -/
public theorem decoded_universal {request moduleName functionName core code}
    (decoded : decode request moduleName functionName = some (core, code))
    (source : Lynx.Result Lynx.Term) (denoted : denote core = some source)
    (fuel : Nat) (property : ConcurrentMachine.Config → Bool)
    (checked : check fuel (reference (.live [] code [] [])) property = true)
    {events : List Lynx.Concurrent.Event} {last : Lynx.Concurrent.Config Lynx.Term}
    {outcome : Lynx.Outcome Lynx.Term}
    (run : Run (.start {} source (fun _ _ => 0)) events last) (terminal : Terminal last outcome) :
    ∃ env queue mailbox value, outcome = .ok (term value) ∧
      property (reference (.stopped env queue mailbox value)) = true :=
  lowered_universal core code source (decode_lower decoded) denoted fuel property checked run terminal

end Lynx.Shen.SingleRootJson
