module

import Lynx.Modules.Erlang.erlang
import Lynx.Shen.LexicalJump
import Lynx
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std

/-! These tests check the exact continuation shape used by the Lean Core
decoder. They assume Core labels are lexically scoped, their fallthrough is a
Lean closure over the label site's local bindings, and jumps are only emitted
for labels accepted by the decoder's scope check. Runtime state is supplied by
`Result.run` at invocation time; it is not part of the captured local scope. -/

namespace LynxTest.ShenLexicalJump

open Lynx Erlang.erlang Lynx.Shen.LexicalJump

private def key : Term := .atom "lexical_jump_state"

private def outerLocals : LocalEnv := [("x", .atom "outer")]

private def innerLocals : LocalEnv := [("x", .atom "inner")] ++ outerLocals

theorem local_lookup_uses_nearest_binding :
    lookupLocal "x" innerLocals = some (.atom "inner") := by
  simp [lookupLocal, innerLocals, outerLocals]

private def valueContinuation (locals : LocalEnv) : Unit → Result Term :=
  capture locals fun saved => .ok ((lookupLocal "x" saved).getD .nil)

private def outerLabel : Label :=
  { name := "L", locals := outerLocals, resume := valueContinuation outerLocals }

private def innerLabel : Label :=
  { name := "L", locals := innerLocals, resume := valueContinuation innerLocals }

theorem label_lookup_uses_nearest_binding :
    (lookupLabel "L" [innerLabel, outerLabel]).map Label.locals = some innerLocals := by
  simp [lookupLabel, innerLabel, innerLocals, outerLocals]

theorem jump_invokes_nearest_label :
    (jump "L" [innerLabel, outerLabel]).map (fun continuation => continuation.run {} []) =
      some (.ok (.atom "inner"), {}) := by
  simp [jump, lookupLabel, innerLabel, valueContinuation, capture,
    innerLocals, outerLocals, lookupLocal]

private def continuationAtLabel : Unit → Result Term :=
  capture outerLocals fun saved =>
    .ok ((lookupLocal "x" saved).getD .nil)

theorem continuation_keeps_label_site_binding :
    continuationAtLabel () = .ok (.atom "outer") := by
  simp [continuationAtLabel, capture, outerLocals, lookupLocal]

/-- The continuation sees the label-site binding, but its environment read runs
in the `Environment` updated immediately before the jump. -/
private def statefulJump : Result Term :=
  withContinuation
    (fun resume =>
      Result.get fun env =>
        Result.set { env with pdict := [(key, .atom "updated")] } (resume ()))
    (capture outerLocals fun saved =>
      Result.get fun env =>
        .ok (.tuple #[
          (lookupLocal "x" saved).getD .nil,
          ((env.pdict.head?).map Prod.snd).getD .nil]))

private def initial : Environment :=
  { pdict := [(key, .atom "before")] }

theorem jump_uses_captured_locals_and_current_runner_state :
    statefulJump.run initial [] =
      (.ok (.tuple #[.atom "outer", .atom "updated"]),
        { initial with pdict := [(key, .atom "updated")] }) := by
  simp [statefulJump, withContinuation, capture, initial, key, outerLocals,
    lookupLocal]

end LynxTest.ShenLexicalJump
