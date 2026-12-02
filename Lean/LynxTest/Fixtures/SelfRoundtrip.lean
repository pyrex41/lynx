module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.lynx_self_roundtrip

section

set_option «match».ignoreUnusedAlts true

def «run/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let _0 ← Erlang.erlang.«self/0» lynxDispatch
  let _ ← Erlang.erlang.«send/2» lynxDispatch _0 (Lynx.Term.atom "hello")
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) =>
      Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
        (fun (_lynxReceiveEnv : Lynx.Environment) (_1 : Lynx.Term) =>
          (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Unit)
            match _1 with
            | Lynx.Term.atom "hello" => Option.some ()
            | _ => lynxReceiveNext () :
            Option Unit))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | () => pure (Lynx.Term.atom "hello")
          | Option.none => pure (Lynx.Term.atom "true"))
    | _ => Lynx.Result.error Lynx.Exception.exhausted)

end

end Erlang.lynx_self_roundtrip
