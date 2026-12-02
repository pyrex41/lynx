module

public import Lynx.Shen.GeneratedReceiveTyped

/-! Restricted interpretation of the actual generated `crg.steps` body.
Calls are supplied as an interface; the callback is not itself a Shen/JIT proof. -/
namespace Lynx.Shen.GeneratedShenSyntax

@[expose] public def dispatchProcedure : Procedure := Id.run do
  let state := Syntax.variable "State"
  let c := fun name => Syntax.call name [state]
  let body := Syntax.append (c "crg.root-self")
    (.append (c "crg.root-send") (.append (c "crg.root-receive")
      (.append (c "crg.root-return") (.append (c "crg.root-handle") (.list [])))))
  return ⟨"crg.steps", [⟨[state], body⟩]⟩

@[expose] public def dispatchSource : String :=
  include_str "../../../Shen/shen/single_root_replay_steps.shen"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem dispatch_source_tokens : procedureSourceMatches dispatchSource dispatchProcedure = true := by
  decide +kernel

/-- Only the dispatcher expression forms are interpreted; unknown forms and
non-list append results block rather than fabricating a transition. -/
@[expose] public def evalDispatch (call : String → SValue → Option SValue) : Nat → Syntax → Bindings → Option SValue
  | 0, _, _ => none
  | _ + 1, .variable name, bindings => lookup name bindings
  | _ + 1, .list [], _ => some (.list [])
  | fuel + 1, .call name [arg], bindings => do
      let value ← evalDispatch call fuel arg bindings
      call name value
  | fuel + 1, .append left right, bindings => do
      let .list xs ← evalDispatch call fuel left bindings | none
      let .list ys ← evalDispatch call fuel right bindings | none
      some (.list (xs ++ ys))
  | _, _, _ => none

@[expose] public def runDispatchSource (call : String → SValue → Option SValue) (state : SValue) : Option SValue :=
  if procedureSourceMatches dispatchSource dispatchProcedure then
    match dispatchProcedure.clauses with
    | clause :: _ => evalDispatch call 20 clause.body [("State", state)]
    | [] => none
  else none

/-- The source-gated dispatcher concatenates every enabled rule in the exact
order of the loaded generated definition, retaining competing choices. -/
public theorem dispatch_correct (call : String → SValue → Option SValue) (state : SValue)
    (self send receive returned handle : List SValue)
    (hself : call "crg.root-self" state = some (.list self))
    (hsend : call "crg.root-send" state = some (.list send))
    (hreceive : call "crg.root-receive" state = some (.list receive))
    (hreturn : call "crg.root-return" state = some (.list returned))
    (hhandle : call "crg.root-handle" state = some (.list handle)) :
    runDispatchSource call state = some (.list (self ++ (send ++ (receive ++ (returned ++ handle))))) := by
  rw [runDispatchSource, dispatch_source_tokens]
  simp [dispatchProcedure, evalDispatch, lookup, hself, hsend, hreceive, hreturn, hhandle]

end Lynx.Shen.GeneratedShenSyntax
