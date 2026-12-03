import LynxTest.ShenSelfKillComplete

/-! Emit the exact Lean-modeled snapshot as inert Shen transport data.
The emitted text is an audit artifact, not a certificate or admission rule.
Its printer is not itself covered by the transport injectivity theorem. -/
open Lynx.Shen.ReplayTransport
open LynxTest.ShenSelfKillComplete

def byteData (s : String) : String :=
  "[jb [" ++ String.intercalate " " (s.toUTF8.data.toList.map fun b => toString b.toNat) ++ "]]"

mutual
  partial def render : Value → String
    | .null => "jnull"
    | .true => "jtrue"
    | .false => "jfalse"
    | .text s => byteData s
    | .integer s => "[ji " ++ byteData s ++ "]"
    | .array xs => "[ja [" ++ String.intercalate " " (renderItems xs) ++ "]]"
    | .object fs => "[jo [" ++ String.intercalate " " (renderEntries fs) ++ "]]"

  partial def renderItems : Items → List String
    | .nil => []
    | .cons value rest => render value :: renderItems rest

  partial def renderEntries : Entries → List String
    | .nil => []
    | .cons key value rest =>
        ("[" ++ byteData key ++ " " ++ render value ++ "]") :: renderEntries rest
end

def main : IO Unit := IO.println (render snapshot)
