import LynxTest.ProofAudit
import LynxTest.Fixtures.HigherOrderJson
import Lynx.Shen.ApplyMapListJson

namespace LynxTest.ShenApplyMapListJson

open Lean Lynx.Shen.ApplyMapListJson

theorem captured_accepted : decode LynxTest.HigherOrderJson.fixture = some () := by decide +kernel

example : (decode Json.null).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badMapReturn).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badMapBinder).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badMapFallback).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badRequiresCallback).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badEnsuresTarget).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badDispatcherTable).isSome = false := by decide +kernel
example : (decode LynxTest.HigherOrderJson.badLawEnsures).isSome = false := by decide +kernel
example : (decode (LynxTest.HigherOrderJson.fixture.setObjVal! "version" (Json.str "0"))).isSome = false := by decide +kernel

/-- The kernel has checked the fixture's map/callback/contract structural
predicates through the same guard used by `decode`. -/
theorem accepted_shape : mapShape LynxTest.HigherOrderJson.fixture = true ∧
    contractsShape LynxTest.HigherOrderJson.fixture = true ∧
    tableShape LynxTest.HigherOrderJson.fixture = true ∧
    lawShape LynxTest.HigherOrderJson.fixture = true := by
  have checked := decode_checked_shape captured_accepted
  exact checked

end LynxTest.ShenApplyMapListJson

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Shen.ApplyMapListJson
  LynxTest.ProofAudit.checkModule `LynxTest.ShenApplyMapListJson
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Shen.ApplyMapListJson.decode_checked_shape
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenApplyMapListJson.captured_accepted
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.ShenApplyMapListJson.accepted_shape
