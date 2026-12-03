import LynxTest.ShenOtpSequenceWorker

set_option linter.unusedVariables false

/-! `seq/3` below is extracted unchanged from the OTP 29.1.2 generated
sequence-length-and-elements fixture; its worker is the existing fixture. -/
namespace Erlang.lists

def «seq/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0, _1, _2 with
      | vFirst@(Lynx.Term.integer _), vLast@(Lynx.Term.integer _), vInc@(Lynx.Term.integer _) =>
        Lynx.Except.guard
          (Lynx.Except.tryWith
            (do
              let _15 ←
                Lynx.Except.orElse
                    (Lynx.Except.andAlso (Erlang.erlang.«>/2» vInc (Lynx.Term.integer 0)) do
                      let _8 ← Erlang.erlang.«-/2» vFirst vInc
                      Erlang.erlang.«=</2» _8 vLast)
                    (Lynx.Except.andAlso (Erlang.erlang.«</2» vInc (Lynx.Term.integer 0)) do
                      let _12 ← Erlang.erlang.«-/2» vFirst vInc
                      Erlang.erlang.«>=/2» _12 vLast)
              let _16 ← Erlang.erlang.«=:=/2» _15 (Lynx.Term.atom "true")
              let _17 ← Erlang.erlang.«and/2» (Lynx.Term.atom "true") _16
              let _18 ← Erlang.erlang.«and/2» (Lynx.Term.atom "true") _17
              Erlang.erlang.«and/2» (Lynx.Term.atom "true") _18)
            (fun vTry => pure vTry)
            (fun lynxException =>
              have vT := Lynx.Exception.classTerm lynxException
              have vR := Lynx.Exception.reason lynxException
              pure (Lynx.Term.atom "false")))
          (fun _ => do
            let _19 ← Erlang.erlang.«-/2» vLast vFirst
            let _20 ← Erlang.erlang.«+/2» _19 vInc
            let vN ← Erlang.erlang.«div/2» _20 vInc
            let _22 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
            let _23 ← Erlang.erlang.«*/2» vInc _22
            let _24 ← Erlang.erlang.«+/2» _23 vFirst
            «seq_loop/4» vN _24 vInc Lynx.Term.nil)
          lynxMatchNext
      | _0, _1, _2 => lynxMatchNext ())
    (fun (_ : Unit) =>
      (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          match _0, _1, _2 with
          | vSame@(Lynx.Term.integer _), _28, Lynx.Term.integer 0 =>
            Lynx.Except.guard
              (do
                let _29 ← Erlang.erlang.«=:=/2» _28 vSame
                Erlang.erlang.«and/2» _29 (Lynx.Term.atom "true"))
              (fun _ => pure (Lynx.Term.list [vSame])) lynxMatchNext
          | _0, _1, _2 => lynxMatchNext ())
        (fun (_ : Unit) =>
          match _0, _1, _2 with
          | vFirst, vLast, vInc =>
            Erlang.erlang.«error/3» (Lynx.Term.atom "badarg") (Lynx.Term.list [vFirst, vLast, vInc])
              (Lynx.Term.list
                [Lynx.Term.tuple
                    #[Lynx.Term.atom "error_info",
                      Lynx.Term.map
                        [(Lynx.Term.atom "module", Lynx.Term.atom "erl_stdlib_errors")]]])))

end Erlang.lists

namespace LynxTest.ShenSequenceWrapper
open LynxTest.ShenOtpSequenceWorker

theorem dispatch (n : Nat) :
    Erlang.lists.«seq/3» (.integer 1) (.integer n) (.integer 1) =
      Erlang.lists.«seq_loop/4» (.integer n) (.integer n) (.integer 1) .nil := by
  simp [Erlang.lists.«seq/3», Erlang.erlang.«>/2_integers»,
    Erlang.erlang.«=</2_integers», Erlang.erlang.«-/2_integers»,
    Erlang.erlang.«+/2_integers», Erlang.erlang.«*/2_integers»,
    Erlang.erlang.«and/2»,
    Lynx.Except.orElse, Lynx.Except.andAlso]

theorem source_length (n : Nat) (positive : 1 ≤ n) :
    ∃ xs : List Int, xs.length = n ∧
      Erlang.lists.«seq/3» (.integer 1) (.integer n) (.integer 1) = .ok (encode xs) := by
  obtain ⟨xs, hlen, hworker⟩ := worker_length n 1 1
  refine ⟨xs, hlen, ?_⟩
  rw [dispatch n]
  have eqn : (1 : Int) + ((n : Int) - 1) = n := by omega
  simpa [eqn] using hworker

run_cmd do
  LynxTest.ProofAudit.checkDeclaration ``dispatch
  LynxTest.ProofAudit.checkDeclaration ``source_length

end LynxTest.ShenSequenceWrapper
