module

public import Lynx.Shen.SingleRootJson
public import Lynx.Shen.SingleRootPortableReplay

/-! A typed closed-request boundary corresponding to the restricted shape of
`sk.closed-reaches`. It is a Lean model, not an interpreter or correctness
proof of Shen, its JSON parser, translator, certificate parser, or process.
In particular acceptance by Shen is not assumed to imply acceptance here.
The JSON supplied here is the single source-file projection expected by
`SingleRootJson.decode`; callers must independently justify that projection. -/
namespace Lynx.Shen.ClosedReachesBinding

open Lean
open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootReplay
open Lynx.Shen.SingleRootPortableReplay

/-- A single closed helper, theorem, and certificate key, after transport and
metadata validation. Lists of files, laws and certificates are deliberately
not accepted at this typed boundary. -/
public structure Request where
  source : Json
  sourceModule : String
  helperName : String
  lawModule : String
  lawName : String
  certificateModule : String
  certificateName : String
  certificateArity : Nat
  trace : List Choice

@[expose] public def accepts (r : Request) : Bool :=
  r.lawModule == r.sourceModule ++ ".laws" &&
  r.certificateModule == r.lawModule &&
  r.certificateName == r.lawName &&
  r.certificateArity == 0 &&
  match SingleRootJson.decode r.source r.sourceModule r.helperName with
  | none => false
  | some (_, code) => check 64 (.live [] code [] []) r.trace "true"

/-- Acceptance binds the decoded helper's denotation to a real Lynx terminal
run returning `true`. This is conditional on the separate denotation equality,
not on an unverified assertion about execution of the Shen implementation. -/
public theorem sound (r : Request) (core : Core) (code : List Instruction)
    (decoded : SingleRootJson.decode r.source r.sourceModule r.helperName = some (core, code))
    (source : Lynx.Result Lynx.Term) (denoted : denote core = some source)
    (accepted : accepts r = true) :
    Lynx.reachable source (.ok (.atom "true")) := by
  have checked : check 64 (.live [] code [] []) r.trace "true" = true := by
    simp only [accepts, decoded, Bool.and_eq_true] at accepted
    exact accepted.2
  have lowered := SingleRootJson.decode_lower decoded
  obtain ⟨message, pattern, result, sourceEq, codeEq, _, _⟩ :=
    root_prefix lowered ({} : Lynx.Environment) rfl
  rw [denoted] at sourceEq
  have sourceEq : source = translated message pattern result := Option.some.inj sourceEq
  subst source
  subst code
  exact check_reaches message pattern result 64 r.trace "true" checked

end Lynx.Shen.ClosedReachesBinding
