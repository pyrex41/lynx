module

import Lynx.Shen.SymbolicDictionaryKeys

open Lynx.Shen.SymbolicDictionaryKeys

private def exampleCompare (a b : Nat) : Comparison :=
  if a = 0 ∨ b = 0 then .unknown else if a = b then .yes else .no

-- An undecided key is not silently treated as distinct.
example : lookup exampleCompare 99 1 [(0, 4), (1, 5)] = none := by decide

-- Removal discards all matches and retains the original order of other keys.
example : remove exampleCompare 1 [(2, 7), (1, 8), (3, 9), (1, 6)] =
    some [(2, 7), (3, 9)] := by decide

-- Lookup stops at the first match, even if a later comparison is unknown.
example : lookup exampleCompare 99 1 [(1, 8), (0, 9)] = some 8 := by decide

#print axioms lookup_stable
#print axioms remove_stable
