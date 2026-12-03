import Lynx.Shen.KnownComparison
import LynxTest.ProofAudit

open Lynx Lynx.Shen.SymbolicDictionaryKeys Lynx.Shen.KnownComparison

example : Lynx.Shen.KnownComparison.compare (.symbol 0) (.symbol 0) = .yes := by decide
example : Lynx.Shen.KnownComparison.compare (.symbol 0) (.symbol 1) = .unknown := by decide
example : Lynx.Shen.KnownComparison.compare (.symbol 0) (.integer 7) = .unknown := by decide
example : Lynx.Shen.KnownComparison.compare (.integer 7) (.integer 8) = .no := by decide
example : Lynx.Shen.KnownComparison.compare (.atom "x") (.atom "y") = .no := by decide
example : Lynx.Shen.KnownComparison.compare (.integer 7) (.atom "7") = .no := by decide

-- Distinct symbols may alias; resolving them must not turn an unknown into
-- evidence that they were distinct.
example : exact (denote (fun _ => .integer 7) (.symbol 0))
    (denote (fun _ => .integer 7) (.symbol 1)) = .yes := by decide
example : lookup Lynx.Shen.KnownComparison.compare (.atom "undefined") (.symbol 0)
    [(.symbol 1, .atom "value")] = none := by decide
example : lookup Lynx.Shen.KnownComparison.compare (.atom "undefined") (.symbol 0)
    [(.integer 1, .atom "other"), (.symbol 0, .atom "value")] = none := by decide
example : remove Lynx.Shen.KnownComparison.compare (.integer 1)
    [(.atom "1", .atom "keep"), (.integer 1, .atom "remove")] =
    some [(.atom "1", .atom "keep")] := by decide

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.KnownComparison
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.KnownComparison.stable
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.KnownComparison.lookup_substitution
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.KnownComparison.remove_substitution
