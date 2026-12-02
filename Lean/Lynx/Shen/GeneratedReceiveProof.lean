module

public import Lynx.Shen.GeneratedReceiveSource

namespace Lynx.Shen.GeneratedShenSyntax

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000


public theorem select_nil (fuel : Nat) (pattern : SValue) :
    callReceive (fuel + 2) "crg.select" [.list [], pattern] = some (.symbol "none") := by
  simp [callReceive, receiveProcedures, selectProcedure, chooseClause, matchArguments,
    matchPattern, matchList, evalReceive]

public theorem select_head (fuel : Nat) (message pattern : SValue) (rest : List SValue)
    (h : equalAtom message pattern = true) :
    callReceive (fuel + 6) "crg.select" [.list (message :: rest), pattern] =
      some (.list [.symbol "selected", message, .list rest]) := by
  simp [callReceive, receiveProcedures, selectProcedure, chooseClause, matchArguments,
    matchPattern, matchList, matchPrefix, bind, lookup, evalReceive, h]

public theorem select_skip (fuel : Nat) (message pattern : SValue) (rest : List SValue)
    (h : equalAtom message pattern = false) :
    callReceive (fuel + 8) "crg.select" [.list (message :: rest), pattern] =
      (callReceive (fuel + 4) "crg.select" [.list rest, pattern]).bind
        (fun selected => callReceive (fuel + 5) "crg.keep" [selected, message]) := by
  conv =>
    lhs
    unfold callReceive
    simp [receiveProcedures, selectProcedure, chooseClause, matchArguments,
      matchPattern, matchList, matchPrefix, bind, lookup, evalReceive, h]
  cases callReceive (fuel + 4) "crg.select" [.list rest, pattern] <;> rfl

public theorem keep_none (fuel : Nat) (skipped : SValue) :
    callReceive (fuel + 2) "crg.keep" [.symbol "none", skipped] = some (.symbol "none") := by
  simp [callReceive, receiveProcedures, selectProcedure, keepProcedure, chooseClause, matchArguments,
    matchPattern, matchList, matchPrefix, bind, lookup, evalReceive]

public theorem keep_selected (fuel : Nat) (message skipped : SValue) (rest : List SValue) :
    callReceive (fuel + 5) "crg.keep" [.list [.symbol "selected", message, .list rest], skipped] =
      some (.list [.symbol "selected", message, .list (skipped :: rest)]) := by
  simp [callReceive, receiveProcedures, selectProcedure, keepProcedure, chooseClause, matchArguments,
    matchPattern, matchList, matchPrefix, bind, lookup, evalReceive]

/-- Declarative first-match scan, recording the unmatched prefix in order. -/
@[expose] public def selectValue (pattern : SValue) : List SValue → Option (SValue × List SValue)
  | [] => none
  | message :: rest =>
    if equalAtom message pattern then some (message, rest)
    else (selectValue pattern rest).map fun (selected, remaining) => (selected, message :: remaining)

@[expose] public def selectedEncoding : Option (SValue × List SValue) → SValue
  | none => .symbol "none"
  | some (message, remaining) => .list [.symbol "selected", message, .list remaining]

public theorem select_correct (pattern : SValue) (mailbox : List SValue) (slack : Nat) :
    callReceive (4 * mailbox.length + slack + 8) "crg.select" [.list mailbox, pattern] =
      some (selectedEncoding (selectValue pattern mailbox)) := by
  induction mailbox with
  | nil => simpa [selectValue, selectedEncoding] using select_nil (slack + 6) pattern
  | cons message rest ih =>
    simp only [List.length_cons, Nat.mul_succ]
    by_cases h : equalAtom message pattern = true
    · rw [show (4 * rest.length + 4) + slack + 8 = (4 * rest.length + slack + 6) + 6 by omega]
      simpa [selectValue, selectedEncoding, h] using
        select_head (4 * rest.length + slack + 6) message pattern rest h
    · have hf : equalAtom message pattern = false := Bool.eq_false_iff.mpr h
      rw [show (4 * rest.length + 4) + slack + 8 = (4 * rest.length + slack + 4) + 8 by omega]
      rw [select_skip (4 * rest.length + slack + 4) message pattern rest hf]
      rw [show 4 * rest.length + slack + 4 + 4 = 4 * rest.length + slack + 8 by omega, ih]
      cases hs : selectValue pattern rest with
      | none =>
        simp only [selectValue, hf, Bool.false_eq_true, ↓reduceIte, hs, Option.map_none, selectedEncoding, Option.bind_some]
        rw [show 4 * rest.length + slack + 4 + 5 = (4 * rest.length + slack + 7) + 2 by omega]
        exact keep_none (4 * rest.length + slack + 7) message
      | some pair =>
        rcases pair with ⟨selected, remaining⟩
        simp only [selectValue, hf, Bool.false_eq_true, ↓reduceIte, hs, Option.map_some, selectedEncoding, Option.bind_some]
        exact keep_selected (4 * rest.length + slack + 4) selected message remaining

public theorem receive_calls_select (fuel : Nat) (env rest queue mailbox : List SValue) (name pattern : String) :
    callReceive (fuel + 20) "crg.root-receive" [.list [.symbol "configuration", .integer 1,
      .list [.list [.symbol "process", .integer 0, .list env,
        .list (.list [.symbol "receive", .string name,
          .list [.symbol "equals", .list [.symbol "literal", .list [.symbol "atom", .string pattern]]]] :: rest),
        .list queue, .list mailbox, .symbol "running"]]]] =
      (callReceive (fuel + 17) "crg.select" [.list mailbox, .list [.symbol "atom", .string pattern]]).bind
        (fun selected => callReceive (fuel + 18) "crg.received" [selected, .list env, .string name,
          .list rest, .list queue, .list mailbox]) := by
  conv =>
    lhs
    unfold callReceive
    simp [receiveProcedures, selectProcedure, keepProcedure, receivedProcedure, receiveProcedure,
      chooseClause, matchArguments, matchPattern, matchList, matchPrefix,
      Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalReceive]
  cases callReceive (fuel + 17) "crg.select" [.list mailbox, .list [.symbol "atom", .string pattern]] <;> rfl
public theorem received_none (fuel : Nat) (env rest queue mailbox : List SValue) (name : String) :
    callReceive (fuel + 2) "crg.received" [.symbol "none", .list env, .string name,
      .list rest, .list queue, .list mailbox] = some (.list []) := by
  simp [callReceive, receiveProcedures, selectProcedure, keepProcedure, receivedProcedure,
    chooseClause, matchArguments, matchPattern, matchList, matchPrefix,
    Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalReceive]
public theorem received_selected (fuel : Nat) (env rest queue remaining mailbox : List SValue) (name : String) (message : SValue) :
    callReceive (fuel + 15) "crg.received" [.list [.symbol "selected", message, .list remaining],
      .list env, .string name, .list rest, .list queue, .list mailbox] =
      some (.list [.list [.symbol "transition", .list [.symbol "receive", .integer 0, message],
        .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
          .list (.list [.string name, message] :: env), .list rest, .list queue,
          .list remaining, .symbol "running"]]]]]) := by
  simp [callReceive, receiveProcedures, selectProcedure, keepProcedure, receivedProcedure,
    chooseClause, matchArguments, matchPattern, matchList, matchPrefix,
    Lynx.Shen.GeneratedShenSyntax.bind, lookup, evalReceive]

end Lynx.Shen.GeneratedShenSyntax
