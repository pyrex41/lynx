module

public import Lynx.Modules.Erlang.erlang

namespace Lynx.Shen.SequentialApply

/-- A completed callback does not read or change the sequential environment.
Both successful and exceptional returns preserve the state at the call site. -/
public theorem lift_preserves_state (result : Except Exception α) (env : Environment)
    (choices : List ScheduleChoice) :
    (Result.ofExcept result).run env choices =
      (match result with
        | .ok value => .ok value
        | .error exception => .error exception, env) := by
  cases result <;> simp [Result.ofExcept]

/-- A selected pure table entry can run at any dispatcher depth, including
zero. Its result and unchanged environment are the same as a completed call. -/
public theorem call_pure {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Array Term → Term.PureFun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.pure body))
    (external : Bool) (captures arguments : Array Term) (size : arguments.size = arity)
    (depth : Nat) (env : Environment) (choices : List ScheduleChoice) :
    ((Dispatcher.ofTable table depth).call
      (.function external moduleName functionName arity captures) arguments).run env choices =
      (Result.ofExcept (body captures arguments)).run env choices := by
  rw [Dispatcher.call_pure entry size]

/-- Explicit `apply/2` on a proper argument list takes the same path as an
array-based call from a translated function application. -/
public theorem apply_pure {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Array Term → Term.PureFun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.pure body))
    (external : Bool) (captures : Array Term) (arguments : List Term) (size : arguments.length = arity)
    (depth : Nat) (env : Environment) (choices : List ScheduleChoice) :
    (Erlang.erlang.«apply/2» (Dispatcher.ofTable table depth)
      (.function external moduleName functionName arity captures)
      (Term.list arguments) : Result).run env choices =
      (Result.ofExcept (body captures arguments.toArray)).run env choices := by
  simpa only [Erlang.erlang.«apply/2», Term.properList?_list, dispatch_result] using
    call_pure entry external captures arguments.toArray (by simpa using size) depth env choices

/-- An effectful entry that never uses its inner dispatcher has identical
behavior at every positive depth. Its write and exception behavior comes
from executing the selected body in the caller's environment. -/
public theorem call_sequential {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Array Term → Term.Fun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.effectful fun _ => body))
    (external : Bool) (captures arguments : Array Term) (size : arguments.size = arity)
    (depth : Nat) (env : Environment) (choices : List ScheduleChoice) :
    ((Dispatcher.ofTable table (depth + 1)).call
      (.function external moduleName functionName arity captures) arguments).run env choices =
      (body captures arguments).run env choices := by
  rw [Dispatcher.call_effectful entry size]

/-- The dispatcher adds one level to the bound for a callback body that can
itself dispatch. The full outcome and final environment are preserved. -/
public theorem nested_call_bound {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Dispatcher → Array Term → Term.Fun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.effectful body))
    (external : Bool) (captures arguments : Array Term) (size : arguments.size = arity)
    (env : Environment) (choices : List ScheduleChoice) (bound : Nat)
    (result : Outcome Term × Environment)
    (stable : ∀ depth, bound ≤ depth →
      (body (Dispatcher.ofTable table depth) captures arguments).run env choices = result) :
    ∀ depth, bound + 1 ≤ depth →
      ((Dispatcher.ofTable table depth).call
        (.function external moduleName functionName arity captures) arguments).run env choices = result := by
  intro depth enough
  cases depth with
  | zero => omega
  | succ depth =>
    rw [Dispatcher.call_effectful entry size]
    exact stable depth (Nat.le_of_succ_le_succ enough)

/-- A pure callback that calls another function value also adds one level to
the required dispatcher depth. The result includes any ordinary exception. -/
public theorem nested_pure_call_bound {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Dispatcher → Array Term → Term.PureFun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.apply body))
    (external : Bool) (captures arguments : Array Term) (size : arguments.size = arity)
    (bound : Nat) (result : Except Exception Term)
    (stable : ∀ depth, bound ≤ depth →
      body (Dispatcher.ofTable table depth) captures arguments = result) :
    ∀ depth, bound + 1 ≤ depth → (Dispatcher.ofTable table depth).pure
      (.function external moduleName functionName arity captures) arguments = result := by
  intro depth enough
  cases depth with
  | zero => omega
  | succ depth =>
    rw [Dispatcher.pure_apply entry size]
    exact stable depth (Nat.le_of_succ_le_succ enough)

/-- Explicit application of a non-dispatching sequential callback shares the
same effect path as direct application. -/
public theorem apply_sequential {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Array Term → Term.Fun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.effectful fun _ => body))
    (external : Bool) (captures : Array Term) (arguments : List Term) (size : arguments.length = arity)
    (depth : Nat) (env : Environment) (choices : List ScheduleChoice) :
    (Erlang.erlang.«apply/2» (Dispatcher.ofTable table (depth + 1))
      (.function external moduleName functionName arity captures)
      (Term.list arguments) : Result).run env choices = (body captures arguments.toArray).run env choices := by
  simpa only [Erlang.erlang.«apply/2», Term.properList?_list, dispatch_result] using
    call_sequential entry external captures arguments.toArray (by simpa using size) depth env choices

/-- Named application uses the table entry of the exact module, function and
arity and then shares the caller's environment just like direct application. -/
public theorem apply_named_sequential {table : Term.FunTable} {moduleName functionName : String}
    {arity : Nat} {body : Array Term → Term.Fun}
    (entry : Dispatcher.find table moduleName functionName arity = some (.effectful fun _ => body))
    (arguments : List Term) (size : arguments.length = arity)
    (depth : Nat) (env : Environment) (choices : List ScheduleChoice) :
    (Erlang.erlang.«apply/3» (Dispatcher.ofTable table (depth + 1))
      (.atom moduleName) (.atom functionName) (Term.list arguments) : Result).run env choices =
      (body #[] arguments.toArray).run env choices := by
  have resolved : (Dispatcher.ofTable table (depth + 1)).resolve
      (.atom moduleName) (.atom functionName) arguments.length =
        some (.function true moduleName functionName arity #[]) := by
    simp [Dispatcher.ofTable, Dispatcher.step, Dispatcher.named, size, entry]
  simpa only [Erlang.erlang.«apply/3», Term.properList?_list, resolved, dispatch_result] using
    call_sequential entry true #[] arguments.toArray (by simpa using size) depth env choices

/-- A precondition with a stable closed result supports the same
eventual-depth implication as the original law. A non-true result cannot
satisfy the premise at any sufficiently large depth. -/
public theorem conditional_of_stable_requirement (requires expects : Nat → Outcome Term)
    (result : Outcome Term) (bound : Nat)
    (stable : ∀ depth, bound ≤ depth → requires depth = result)
    (checked : result = .ok Term.true →
      ∃ needed, ∀ depth, needed ≤ depth → expects depth = .ok Term.true)
    (premise : ∃ needed, ∀ depth, needed ≤ depth → requires depth = .ok Term.true) :
    ∃ needed, ∀ depth, needed ≤ depth → expects depth = .ok Term.true := by
  obtain ⟨needed, returnsTrue⟩ := premise
  exact checked ((stable (max bound needed) (Nat.le_max_left ..)).symm.trans
    (returnsTrue (max bound needed) (Nat.le_max_right ..)))

end Lynx.Shen.SequentialApply
