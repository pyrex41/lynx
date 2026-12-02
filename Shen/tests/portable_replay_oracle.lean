import Lean
import Lynx.Shen.SingleRootPortableReplay
import Lynx.Shen.SingleRootJson

/-! Test-only JSON decoding and executable comparison, outside the proof. -/
open Lean Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.SingleRootPortableReplay Lynx.Shen.SingleRootJson

private def field (j : Json) (key : String) : Option Json := (j.getObjVal? key).toOption
private def arr (j : Json) : Option (List Json) := j.getArr?.toOption.map Array.toList
private def str (j : Json) : Option String := j.getStr?.toOption
private def nat (j : Json) : Option Nat := j.getNat?.toOption
private def atom (j : Json) : Option String := do
  let [tag, payload] ← arr j | none
  if (← str tag) != "atom" then none else str payload
private def root (j : Json) : Option Unit := do
  if (← nat j) = 0 then some () else none
private def event (j : Json) : Option Event := do
  let values ← arr j
  match values with
  | [tag, id] =>
    root id
    if (← str tag) = "self" then some (.self 0) else none
  | [tag, id, value] =>
    root id
    let name ← atom value
    match ← str tag with
    | "receive" => some (.receive 0 (.atom name))
    | "exit" => some (.exit 0 (.atom name))
    | _ => none
  | [tag, id, destination, value] =>
    root id
    root destination
    let name ← atom value
    match ← str tag with
    | "send" => some (.send 0 0 (.atom name))
    | "handle" => some (.handle 0 0 (.atom name))
    | _ => none
  | _ => none
private def step (j : Json) : Option Choice := do
  let index ← nat (← field j "index")
  let action ← event (← field j "event")
  pure ⟨index, action⟩
private def goal (j : Json) : Option String := do
  if (← str (← field j "kind")) != "atom" then none else str (← field j "value")
private def certificate (j : Json) : Option (String × List Choice) := do
  if (← str (← field j "version")) != "single-root-replay-v1" then none else
    pure ((← goal (← field j "goal")), (← (← arr (← field j "trace")).mapM step))
private def probe (request cert : Json) (fuel : Nat) : Bool :=
  match decode request "Erlang.lynx_self_roundtrip" "run", certificate cert with
  | some (_, code), some (wanted, choices) =>
    check fuel (.live [] code [] []) choices wanted
  | _, _ => false

def main (args : List String) : IO UInt32 := do
  match args with
  | [requestFile, certificateFile, fuelText] =>
    let requestText ← IO.FS.readFile requestFile
    let certText ← IO.FS.readFile certificateFile
    match Json.parse requestText, Json.parse certText, fuelText.toNat? with
    | .ok request, .ok (.arr certs), some fuel =>
      IO.println (Json.compress <| Json.arr <| certs.map (fun cert => toJson (probe request cert fuel)))
      return 0
    | _, _, _ => IO.eprintln "invalid audit input"; return 1
  | _ => IO.eprintln "usage: portable_replay_oracle.lean request certs fuel"; return 1
