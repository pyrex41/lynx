module

public import Lynx.Shen.GeneratedDriverContracts

/-! A contract-level witness for the exact source-linked driver. The callback
contracts are assumptions until the decoder and generated helper implementations
are independently refined; this module does not enable certificate acceptance. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

@[expose] public def stateEncoding : LocalState → SValue
  | .live env code queue mailbox => liveEncoding env code queue mailbox
  | .stopped env queue mailbox result =>
    .list [.symbol "configuration", .integer 1, .list [.list [.symbol "process", .integer 0,
      .list (envEncoding env), .list [], .list (queueEncoding queue), .list (mailboxEncoding mailbox),
      .list [.symbol "done", valueEncoding result]]]]

/-- Encodable portable transitions carry exactly the corresponding typed next
state encoding, not merely a state of the same shape. -/
public theorem encodeOne_portable_state (event : PortableEvent) (next : LocalState) (encoded : SValue)
    (h : encodeOne codeEncoding (portableEventMeaning event, next) = some encoded) :
    encoded = .list [.symbol "transition", portableEventEncoding event, stateEncoding next] := by
  cases event <;> cases next <;>
    simp_all [encodeOne, branchEncoding, portableEventMeaning, portableEventEncoding, stateEncoding,
      liveEncoding, valueEncoding]

/-- Callback contracts and typed choices for a successful finite driver run.
The exact root dispatcher, not an arbitrary callback output, determines the
available transitions. `cr.step`, decision, pick, decrement and terminal atom
checks remain explicit external contracts. -/
public inductive DriverWitness (external : String → List SValue → Option SValue) (goal : String) :
    Nat → LocalState → List SValue → List Choice → LocalState → Prop where
  | done (depth : Nat) (env : Env) (queue mailbox : List Value)
      (terminalDecision : external "crg.decision"
        [.symbol "true", boolValue (Int.ofNat depth > 0), .symbol "true", .symbol "true", .symbol "true"] =
          some (.symbol "terminal"))
      (atomGoal : external "crg.atom-goal" [.string goal, .string goal] = some (.symbol "true")) :
      DriverWitness external goal depth (.stopped env queue mailbox (.atom goal)) [] []
        (.stopped env queue mailbox (.atom goal))
  | step (depth : Nat) (env : Env) (code : List Instruction) (queue mailbox : List Value)
      (valid : LiteralCode code) (raw : SValue) (raws : List SValue) (choices : List Choice)
      (index : Nat) (actual expected : PortableEvent) (next final : LocalState) (steps : List SValue)
      (portableIndex : index < 2)
      (equal : actual = expected)
      (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
        some (portableEventMeaning actual, next))
      (decision : external "crg.decision" [.symbol "false", .symbol "true", .symbol "true", .symbol "true", .symbol "true"] =
        some (.symbol "continue-step"))
      (decode : external "cr.step" [raw] = some (.list [.symbol "found", .integer (Int.ofNat index), portableEventEncoding expected]))
      (dispatch : external "crg.steps" [liveEncoding env code queue mailbox] = some (.list steps))
      (dispatchExact : runDispatchSource (modeledCall (4 * mailbox.length + 28))
        (liveEncoding env code queue mailbox) = some (.list steps))
      (pick : external "crg.pick" [.integer (Int.ofNat index), .list steps] =
        (steps[index]?).map (fun value => .list [.symbol "found", value]))
      (decrement : external "crg.decrement" [.integer (Int.ofNat (depth + 1))] = some (.integer (Int.ofNat depth)))
      (tail : DriverWitness external goal depth next raws choices final) :
      DriverWitness external goal (depth + 1) (.live env code queue mailbox) (raw :: raws)
        (⟨index, portableEventMeaning expected⟩ :: choices) final

public theorem DriverWitness.literal {external goal depth state raws choices final}
    (witness : DriverWitness external goal depth state raws choices final) : LiteralState state := by
  cases witness with
  | done => trivial
  | step _ _ _ _ _ valid => exact valid

/-- The contracted witness also replays in the established typed source model. -/
public theorem DriverWitness.sourceReplay {external goal depth state raws choices final}
    (witness : DriverWitness external goal depth state raws choices final) :
    sourceReplay depth state choices = some final := by
  induction witness with
  | done depth => cases depth <;> rfl
  | @step depth env code queue mailbox valid raw raws choices index actual expected next final steps
      portableIndex equal chosen decision decode dispatch dispatchExact pick decrement tail ih =>
    have nextValid : LiteralState next := tail.literal
    rw [sourceReplay_eq (depth + 1) (.live env code queue mailbox) valid]
    rw [sourceReplay_eq depth next nextValid] at ih
    simp [Lynx.Shen.GeneratedRootReplay.replay, chosen, equal, ih]

/-- Every selected branch in a contracted witness is exactly the branch passed
to the driver's pick callback. -/
public theorem selected_state_encoding (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) (index : Nat) (actual : PortableEvent) (next : LocalState)
    (steps : List SValue)
    (chosen : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[index]? =
      some (portableEventMeaning actual, next))
    (dispatchExact : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list steps)) :
    steps[index]? = some (.list [.symbol "transition", portableEventEncoding actual, stateEncoding next]) := by
  have hvalues : encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) =
      some steps := by
    have h := composed_steps env code valid queue mailbox
    rw [dispatchExact] at h
    cases hv : encodeMany codeEncoding (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) with
    | none => simp [hv] at h
    | some values =>
      simp [hv] at h
      subst steps
      rfl
  obtain ⟨encoded, hselected, hencoded⟩ := encodeMany_get codeEncoding
    (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) steps index
    (portableEventMeaning actual, next) hvalues chosen
  rw [encodeOne_portable_state actual next encoded hencoded] at hselected
  exact hselected

/-- With the explicit callback contracts, the loaded driver interpretation
replays the whole witness and reports its terminal success. -/
public theorem DriverWitness.driver {external goal depth state raws choices final}
    (witness : DriverWitness external goal depth state raws choices final) :
    runDriverSource external (12 * raws.length + 20) "cr.replay"
      [.list raws, stateEncoding state, .string goal, .integer (Int.ofNat depth)] =
      some (.list [.symbol "witness"]) := by
  induction witness with
  | done depth env queue mailbox terminalDecision atomGoal =>
    rw [driver_source_run]
    have route := driver_replay_empty external 8 depth
      (stateEncoding (.stopped env queue mailbox (.atom goal))) (.string goal) terminalDecision
    have terminal := source_terminal external 6 (.string goal) (.string goal)
      (.list (envEncoding env)) (.list []) (.list (queueEncoding queue)) (.list (mailboxEncoding mailbox)) atomGoal
    rw [driver_source_run] at terminal
    simpa [stateEncoding, valueEncoding] using route.trans terminal
  | @step depth env code queue mailbox valid raw raws choices index actual expected next final steps
      portableIndex equal chosen decision decode dispatch dispatchExact pick decrement tail ih =>
    have selected := selected_state_encoding env code valid queue mailbox index actual next steps chosen dispatchExact
    have picked : external "crg.pick" [.integer (Int.ofNat index), .list steps] =
        some (.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, stateEncoding next]]) := by
      rw [pick, selected]
      rfl
    have one := source_driver_step external (12 * raws.length + 12) depth raw
      (liveEncoding env code queue mailbox) (.string goal) (.integer (Int.ofNat index)) (stateEncoding next)
      raws steps actual expected equal decision decode dispatch picked decrement
    rw [driver_source_run] at ih
    have total : 12 * (raw :: raws).length + 20 = (12 * raws.length + 12) + 20 := by simp [Nat.mul_succ]
    rw [total]
    simp only [stateEncoding]
    have castEq : Int.ofNat (depth + 1) = Int.ofNat depth + 1 := by exact Int.natCast_add depth 1
    rw [castEq]
    change runDriverSource external (12 * raws.length + 12 + 20) "cr.replay"
      [.list (raw :: raws), liveEncoding env code queue mailbox, .string goal, .integer ((depth : Int) + 1)] = _
    rw [one]
    simpa [stateEncoding, Nat.add_assoc] using ih

/-- A contracted driver witness for the established closed translated program
reaches the same terminal result in the actual Lynx concurrency model. -/
public theorem DriverWitness.reaches (external : String → List SValue → Option SValue)
    (message pattern result : String) (depth : Nat) (raws : List SValue) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (witness : DriverWitness external result depth
      (.live [] [.self "$self", .send "$send" (.literal (.pid 0)) (.literal (.atom message)),
        .receive "$receive" (.equals (.literal (.atom pattern))), .returnValue (.literal (.atom result))] [] [])
      raws choices (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  exact sourceReplay_reaches message pattern result depth choices env queue mailbox value witness.sourceReplay

end Lynx.Shen.GeneratedShenSyntax
