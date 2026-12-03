module

public import Lynx.Shen.ReplayTransportDriver
public import Lynx.Shen.ConcurrentRefinement
public import LynxTest.ShenGeneratedSelfKill
public import LynxTest.ShenSelfKillBinding
meta import LynxTest.ShenSelfKillBinding
meta import LynxTest.ProofAudit

/-! A small, precise bridge for the exit call in the generated child. This is
not a translation proof for the enclosing Core program or Shen's scheduler. -/
@[expose] public section
namespace LynxTest.ShenSelfKillSyntax

open Lynx.Shen.ReplayTransport
open Lynx.Shen.GeneratedShenSyntax
open Lynx.Concurrent

/-- Span-free Core node at `self_kill/0-fun-0-`'s second bind. Field order is
the captured JSON order. -/
def exitCall : Value :=
  .object (.cons "args"
    (.array (.cons
      (.object (.cons "kind" (.text "var") (.cons "name" (.integer "1") .nil)))
      (.cons (.object (.cons "kind" (.text "atom") (.cons "value" (.text "alma") .nil))) .nil)))
    (.cons "kind" (.text "remote_call")
    (.cons "module" (.text "Erlang.erlang")
    (.cons "name" (.text "exit")
    (.cons "purity" (.text "concurrent") .nil)))))

def exitFields : List (String × SValue) :=
  [("args", .list [.symbol "ja", .list [
      fieldObjectEncoding [("kind", .string "var"), ("name", .list [.symbol "ji", .string "1"])],
      fieldObjectEncoding [("kind", .string "atom"), ("value", .string "alma")]]]),
   ("kind", .string "remote_call"),
   ("module", .string "Erlang.erlang"),
   ("name", .string "exit"),
   ("purity", .string "concurrent")]

/- Convert the transport model back to JSON for the executable provenance
check. This is not a proof about the external JSON parser. -/
mutual
  private partial def toJson : Value → Lean.Json
    | .text s => .str s
    | .integer s => (Lean.Json.parse s).toOption.getD .null
    | .true => .bool true
    | .false => .bool false
    | .null => .null
    | .array xs => .arr (itemsJson xs).toArray
    | .object fs => Lean.Json.mkObj (fieldsJson fs)

  private partial def itemsJson : Items → List Lean.Json
    | .nil => []
    | .cons value rest => toJson value :: itemsJson rest

  private partial def fieldsJson : Entries → List (String × Lean.Json)
    | .nil => []
    | .cons key value rest => (key, toJson value) :: fieldsJson rest
end

#eval do
  let check : Except String Bool := do
    let request ← ShenSelfKillBinding.captured
    let files ← (← request.getObjVal? "files").getArr?
    let some source := files[0]? | throw "missing source"
    let contents ← (← source.getObjVal? "contents").getArr?
    let some child := contents[1]? | throw "missing child"
    let body ← child.getObjVal? "body"
    let body ← body.getObjVal? "body"
    let call ← body.getObjVal? "computation"
    pure (ShenSelfKillBinding.normalize call == toJson exitCall)
  match check with
  | .ok true => pure ()
  | _ => throw <| IO.userError s!"captured exit node differs from transport model: {repr check}"
  IO.println "Captured self-exit Core node matches the transport model"

/-- Transport's structural decoder produces the exact Shen object consumed by
the generated field accessor. This does not model JSON byte parsing. -/
theorem exit_transport :
    toSValue (expected exitCall) = some (fieldObjectEncoding exitFields) := by
  rfl

theorem exit_wire {Bytes : Type} (bytes : String → Bytes) (unbytes : Bytes → String)
    (roundtrip : ∀ s, unbytes (bytes s) = s) :
    toSValue (Lynx.Shen.ReplayTransport.decode unbytes (encode bytes exitCall)) =
      some (fieldObjectEncoding exitFields) := by
  rw [decode_encode bytes unbytes roundtrip]
  exact exit_transport

/-- Executing the extracted Shen `sd.get` source on this node selects the
synchronous `exit` operation, not `exit_signal`. -/
theorem exit_name_source :
    runFieldSource (2 * exitFields.length + 10) "sd.get"
      [fieldObjectEncoding exitFields, .string "name"] = some (.string "exit") := by
  simpa [exitFields, fieldLookup, lookupEncoding] using
    get_source_exact "name" exitFields 0

theorem exit_purity_source :
    runFieldSource (2 * exitFields.length + 10) "sd.get"
      [fieldObjectEncoding exitFields, .string "purity"] = some (.string "concurrent") := by
  simpa [exitFields, fieldLookup, lookupEncoding] using
    get_source_exact "purity" exitFields 0

/-- The guard node compares message variable `4` with captured child pid. -/
def guardCall : Value :=
  .object (.cons "args"
    (.array (.cons
      (.object (.cons "kind" (.text "var") (.cons "name" (.integer "4") .nil)))
      (.cons (.object (.cons "kind" (.text "var")
        (.cons "name" (.text "_child@1") .nil))) .nil)))
    (.cons "kind" (.text "remote_call")
    (.cons "module" (.text "Erlang.erlang")
    (.cons "name" (.text "=:=")
    (.cons "purity" (.text "pure") .nil)))))

def guardFields : List (String × SValue) :=
  [("args", .list [.symbol "ja", .list [
      fieldObjectEncoding [("kind", .string "var"), ("name", .list [.symbol "ji", .string "4"])],
      fieldObjectEncoding [("kind", .string "var"), ("name", .string "_child@1")]]]),
   ("kind", .string "remote_call"), ("module", .string "Erlang.erlang"),
   ("name", .string "=:="), ("purity", .string "pure")]

theorem guard_transport :
    toSValue (expected guardCall) = some (fieldObjectEncoding guardFields) := by
  rfl

theorem guard_name_source :
    runFieldSource (2 * guardFields.length + 10) "sd.get"
      [fieldObjectEncoding guardFields, .string "name"] = some (.string "=:=") := by
  simpa [guardFields, fieldLookup, lookupEncoding] using
    get_source_exact "name" guardFields 0

theorem guard_purity_source :
    runFieldSource (2 * guardFields.length + 10) "sd.get"
      [fieldObjectEncoding guardFields, .string "purity"] = some (.string "pure") := by
  simpa [guardFields, fieldLookup, lookupEncoding] using
    get_source_exact "purity" guardFields 0

/-- The corresponding emitted operation is precisely the synchronous request
for the decoded reason. -/
theorem emitted_exit (dispatch : Lynx.Dispatcher) (id : Lynx.PID) :
    Erlang.erlang.«exit/2» dispatch (.pid id) (.atom "alma") =
      .request (.exit id (.atom "alma") true) .ok := by
  rfl

/-- The request produced by the emitted operation is scheduled as a wait;
unlike the asynchronous mutation, it cannot immediately run the continuation.
This holds in any state where the sender does not trap exits. -/
theorem emitted_exit_task (state : State) (id : Lynx.PID)
    (next : Lynx.Term → Lynx.Result Lynx.Term)
    (finish : Except Lynx.Exception Lynx.Term → Option (Except Lynx.Exception Lynx.Term))
    (nontrapping : (state.process id).trapExit = false) :
    let computation := Lynx.Result.request (.exit id (.atom "alma") true) next
    (Task.mk computation finish none).own state id =
      [{ event := .request id (.exit id (.atom "alma") true) none
         state := state.send id id (.exit (.atom "alma") false true)
         tasks := [(id, ⟨computation, finish, some (.exit, next)⟩)] }] := by
  exact (Lynx.Shen.ConcurrentRefinement.self_exit_task_flag state id (.atom "alma")
    next finish nontrapping).1

/-- The emitted self-exit is a real `Config.Step`, not merely a task-level
transition. The premise that the full program reaches this configuration is a
separate obligation. -/
theorem emitted_exit_step (state : State) (id : Lynx.PID)
    (next : Lynx.Term → Lynx.Result Lynx.Term)
    (finish : Except Lynx.Exception Lynx.Term → Option (Except Lynx.Exception Lynx.Term))
    (nontrapping : (state.process id).trapExit = false) :
    let computation := Lynx.Result.request (.exit id (.atom "alma") true) next
    let task : Lynx.Concurrent.Task Lynx.Term := ⟨computation, finish, none⟩
    let transition : Transition Lynx.Term :=
      { event := .request id (.exit id (.atom "alma") true) none
        state := state.send id id (.exit (.atom "alma") false true)
        tasks := [(id, ⟨computation, finish, some (.exit, next)⟩)] }
    Step (.running state [(id, task)] none false) transition.event
      (transition.apply [] [] none false) := by
  simp [Step, Config.successors, splits, Lynx.Concurrent.Kernel.append_eq,
    Lynx.Concurrent.Kernel.flatMap_eq, Lynx.Concurrent.Kernel.map_eq,
    Task.transitions, emitted_exit_task state id next finish nontrapping]

end LynxTest.ShenSelfKillSyntax

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillSyntax
