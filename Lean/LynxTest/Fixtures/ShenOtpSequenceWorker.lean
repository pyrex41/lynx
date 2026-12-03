module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

/-! Extracted unchanged from the `Erlang.lists` translation produced by
`LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/otp/lists.exs`, OTP 29.1.2
(stdlib 8.1.1), sequence-length-and-elements law. -/

@[expose] public section
namespace Erlang.lists

def «seq_loop/4» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) (_3 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0, _1, _2, _3 with
      | vN, vX, vD, vL =>
        Lynx.Except.guard (Erlang.erlang.«>=/2» vN (Lynx.Term.integer 4))
          (fun _ => do
            let vY ← Erlang.erlang.«-/2» vX vD
            let vZ ← Erlang.erlang.«-/2» vY vD
            let vW ← Erlang.erlang.«-/2» vZ vD
            let _8 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 4)
            let _7 ← Erlang.erlang.«-/2» vW vD
            «seq_loop/4» _8 _7 vD
                (Lynx.Term.cons vW (Lynx.Term.cons vZ (Lynx.Term.cons vY (Lynx.Term.cons vX vL)))))
          lynxMatchNext)
    (fun (_ : Unit) =>
      (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          match _0, _1, _2, _3 with
          | vN, vX, vD, vL =>
            Lynx.Except.guard (Erlang.erlang.«>=/2» vN (Lynx.Term.integer 2))
              (fun _ => do
                let vY ← Erlang.erlang.«-/2» vX vD
                let _11 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 2)
                let _10 ← Erlang.erlang.«-/2» vY vD
                «seq_loop/4» _11 _10 vD (Lynx.Term.cons vY (Lynx.Term.cons vX vL)))
              lynxMatchNext)
        (fun (_ : Unit) =>
          match _0, _1, _2, _3 with
          | Lynx.Term.integer 1, vX, _16, vL => pure (Lynx.Term.cons vX vL)
          | Lynx.Term.integer 0, _17, _18, vL => pure vL
          | _15, _14, _13, _12 =>
            Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))))
partial_fixpoint

end Erlang.lists
