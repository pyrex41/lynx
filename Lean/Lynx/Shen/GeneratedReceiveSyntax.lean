module

public import Lynx.Shen.GeneratedShenSyntax

/-! Bounded first-order syntax for the generated receive helper procedures.
It models only finite proper lists, the atom comparison used by this fragment,
ordered clauses and the calls in these four definitions. -/
namespace Lynx.Shen.GeneratedShenSyntax

public structure Clause where
  patterns : List Syntax
  body : Syntax

public structure Procedure where
  name : String
  clauses : List Clause

@[expose] public def selectProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list
  let p := Syntax.prefix; let c := Syntax.call
  return ⟨"crg.select", [
    ⟨[l [], .wildcard], t "none"⟩,
    ⟨[p [v "Message"] (v "More"), v "Pattern"],
      .ifEqual (v "Message") (v "Pattern") (l [t "selected", v "Message", v "More"])
        (c "crg.keep" [c "crg.select" [v "More", v "Pattern"], v "Message"])⟩]⟩

@[expose] public def keepProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let l := Syntax.list; let p := Syntax.prefix
  return ⟨"crg.keep", [⟨[t "none", .wildcard], t "none"⟩,
    ⟨[l [t "selected", v "Message", v "More"], v "Skipped"],
      l [t "selected", v "Message", p [v "Skipped"] (v "More")]⟩]⟩

@[expose] public def receivedProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let n := Syntax.number
  let l := Syntax.list; let p := Syntax.prefix
  let pat := [l [t "selected", v "Message", v "Remaining"], v "Env", v "Name",
    v "More", v "Queue", v "Mailbox"]
  let process := l [t "process", n 0, p [l [v "Name", v "Message"]] (v "Env"),
    v "More", v "Queue", v "Remaining", t "running"]
  let result := l [l [t "transition", l [t "receive", n 0, v "Message"],
    l [t "configuration", n 1, l [process]]]]
  return ⟨"crg.received", [⟨pat, result⟩, ⟨List.replicate 6 .wildcard, l []⟩]⟩

@[expose] public def receiveProcedure : Procedure := Id.run do
  let t := Syntax.token; let v := Syntax.variable; let n := Syntax.number
  let l := Syntax.list; let p := Syntax.prefix; let c := Syntax.call
  let receive := l [t "receive", v "Name", l [t "equals", l [t "literal", l [t "atom", v "Pattern"]]]]
  let pat := l [t "configuration", n 1, l [l [t "process", n 0, v "Env",
    p [receive] (v "More"), v "Queue", v "Mailbox", t "running"]]]
  let body := c "crg.received" [c "crg.select" [v "Mailbox", l [t "atom", v "Pattern"]],
    v "Env", v "Name", v "More", v "Queue", v "Mailbox"]
  return ⟨"crg.root-receive", [⟨[pat], body⟩, ⟨[.wildcard], l []⟩]⟩

@[expose] public def receiveProcedures : List Procedure :=
  [selectProcedure, keepProcedure, receivedProcedure, receiveProcedure]

@[expose] public def renderClause (clause : Clause) : String :=
  clause.patterns.foldr (fun pat acc => render pat ++ " " ++ acc) "" ++ "-> " ++ render clause.body ++ " "

@[expose] public def renderProcedure (proc : Procedure) : String :=
  "(define " ++ proc.name ++ " " ++ proc.clauses.foldr (fun clause acc => renderClause clause ++ acc) "" ++ ")"

@[expose] public def renderProcedures (procs : List Procedure) : String :=
  procs.foldr (fun proc acc => renderProcedure proc ++ " " ++ acc) ""

@[expose] public def matchArguments : List Syntax → List SValue → Bindings → Option Bindings
  | [], [], bindings => some bindings
  | p :: ps, v :: vs, bindings => do
      let next ← matchPattern p v bindings
      matchArguments ps vs next
  | _, _, _ => none

@[expose] public def chooseClause : List Clause → List SValue → Option (Syntax × Bindings)
  | [], _ => none
  | clause :: rest, args =>
    match matchArguments clause.patterns args [] with
    | some bindings => some (clause.body, bindings)
    | none => chooseClause rest args

/-- Comparison covers the atom literal used as the scan pattern. -/
@[expose] public def equalAtom : SValue → SValue → Bool
  | .list [.symbol "atom", .string actual], .list [.symbol "atom", .string expected] => actual == expected
  | _, _ => false

mutual
  /-- Fuel limits both evaluation nesting and recursion. Exhaustion is `none`. -/
  @[expose] public def evalReceive : Nat → Syntax → Bindings → Option SValue
    | 0, _, _ => none
    | fuel + 1, expression, bindings =>
      match expression with
      | .token text => some (.symbol text)
      | .number n => some (.integer n)
      | .variable name => lookup name bindings
      | .wildcard => none
      | .list expressions => (expressions.mapM (fun e => evalReceive fuel e bindings)).map SValue.list
      | .prefix expressions tail => do
        let values ← expressions.mapM (fun e => evalReceive fuel e bindings)
        let .list rest ← evalReceive fuel tail bindings | none
        pure (.list (values ++ rest))
      | .append left right => do
        let .list xs ← evalReceive fuel left bindings | none
        let .list ys ← evalReceive fuel right bindings | none
        pure (.list (xs ++ ys))
      | .ifEqual left right yes no => do
        let x ← evalReceive fuel left bindings
        let y ← evalReceive fuel right bindings
        evalReceive fuel (if equalAtom x y then yes else no) bindings
      | .call name args => do
        let values ← args.mapM (fun e => evalReceive fuel e bindings)
        callReceive fuel name values
  @[expose] public def callReceive : Nat → String → List SValue → Option SValue
    | 0, _, _ => none
    | fuel + 1, name, args => do
      let procedure ← receiveProcedures.find? (fun p => p.name == name)
      let (body, bindings) ← chooseClause procedure.clauses args
      evalReceive fuel body bindings
end

end Lynx.Shen.GeneratedShenSyntax
