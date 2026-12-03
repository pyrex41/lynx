module

public import Lynx.Shen.ShenSingleRootAllRuns

/-! Elapsed-independent guarantees from an explicit runtime check.

The check is over the actual Lynx computation, not the separate reference
verdict. Requiring `uncanceled` makes its zero-elapsed result valid for every
elapsed function without assuming that arbitrary computations are timer-free. -/

namespace Lynx.Shen.RootElapsed

open Lynx Lynx.Concurrent
open Lynx.Shen.SingleRootCore Lynx.Shen.SingleRootJson
open Lynx.Shen.SingleRootSimulation Lynx.Shen.ConcurrentMachine

/-- A zero-elapsed runtime check that rules out live timer cancellations proves
the actual concurrent law, for all schedules and elapsed functions. -/
public theorem checked_concurrent (source : Result Term) (depth : Nat)
    (checked : check (fun last => last.outcome.isTrue && last.uncanceled) depth
      (.start {} source (fun _ _ => 0)) = true) :
    Lynx.concurrent source (.ok Term.true) := by
  exact Lynx.concurrent_of_check source Outcome.isTrue depth
    (.uncanceled checked) (fun _ => Outcome.eq_of_isTrue)

/-- The same guarantee for a decoded source, conditional on the explicit
source denotation and an actual-runtime check. -/
public theorem decoded_checked_concurrent {request moduleName functionName core code source}
    (_decoded : decode request moduleName functionName = some (core, code))
    (_denoted : denote core = some source) (depth : Nat)
    (checked : check (fun last => last.outcome.isTrue && last.uncanceled) depth
      (.start {} source (fun _ _ => 0)) = true) :
    Lynx.concurrent source (.ok Term.true) :=
  checked_concurrent source depth checked

/-- Every terminal run of the matching translated fragment returns its
literal result, independently of both scheduling and elapsed time. -/
public theorem matching_concurrent (message result : String) :
    Lynx.concurrent (translated message message result) (.ok (.atom result)) := by
  apply Lynx.concurrent_of_check _ (fun (out : Outcome Term) => match out with
    | .ok (.atom x) => x == result
    | _ => false) 12
  · apply Checked.uncanceled
    cbv
  · intro out h
    cases out with
    | error e => simp at h
    | deadlock => simp at h
    | ok value => cases value <;> simp_all

/-- A decoded and denoted source of matching shape has the same all-elapsed
concurrent result. The explicit shape is not a claim about translator parity. -/
public theorem decoded_matching_concurrent {request moduleName functionName core code source}
    (_decoded : decode request moduleName functionName = some (core, code))
    (denoted : denote core = some source) (message result : String)
    (shape : denote core = some (translated message message result)) :
    Lynx.concurrent source (.ok (.atom result)) := by
  have eq : source = translated message message result := Option.some.inj (denoted.symm.trans shape)
  subst source
  exact matching_concurrent message result

end Lynx.Shen.RootElapsed
