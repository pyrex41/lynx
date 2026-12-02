module

public import Lynx.Shen.GeneratedComposed

/-! A typed replay that consults the source-gated dispatcher at every step.
This is a model-level bridge; the Shen replay driver, reader and JSON parser
remain separate executable-refinement obligations. -/
namespace Lynx.Shen.GeneratedShenSyntax

open Lynx.Shen.ConcurrentMachine Lynx.Shen.SingleRootSimulation
open Lynx.Shen.SingleRootReplay Lynx.Shen.GeneratedRootReplay
open Lynx.Shen.RootStepSpec Lynx.Shen.SingleRootReplayGenerated

/-- Successful per-branch encoding preserves the number of choices. -/
public theorem encodeMany_length (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) (values : List SValue)
    (h : encodeMany code branches = some values) : values.length = branches.length := by
  induction branches generalizing values with
  | nil =>
    simp [encodeMany] at h
    simp [h]
  | cons branch rest ih =>
    have h' : (do
        let value ← encodeOne code branch
        let remaining ← encodeMany code rest
        pure (value :: remaining)) = some values := by
      simpa [encodeMany] using h
    cases hv : encodeOne code branch with
    | none => simp [hv] at h'
    | some value =>
      cases hr : encodeMany code rest with
      | none => simp [hv, hr] at h'
      | some remaining =>
        simp [hv, hr] at h'
        subst values
        simp [ih remaining hr]

/-- The selected encoded choice is exactly the encoding of the typed choice. -/
public theorem encodeMany_get (code : List Instruction → List SValue)
    (branches : List (Event × LocalState)) (values : List SValue)
    (index : Nat) (branch : Event × LocalState)
    (h : encodeMany code branches = some values) (chosen : branches[index]? = some branch) :
    ∃ value, values[index]? = some value ∧ encodeOne code branch = some value := by
  induction branches generalizing values index with
  | nil => simp at chosen
  | cons head rest ih =>
    have h' : (do
        let value ← encodeOne code head
        let remaining ← encodeMany code rest
        pure (value :: remaining)) = some values := by
      simpa [encodeMany] using h
    cases hv : encodeOne code head with
    | none => simp [hv] at h'
    | some value =>
      cases hr : encodeMany code rest with
      | none => simp [hv, hr] at h'
      | some remaining =>
        simp [hv, hr] at h'
        subst values
        cases index with
        | zero =>
          simp at chosen
          subst branch
          exact ⟨value, rfl, hv⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at chosen ⊢
          exact ih remaining index hr chosen

public theorem encoded_steps_exists (env : Env) (code : List Instruction) (valid : LiteralCode code)
    (queue mailbox : List Value) :
    ∃ values, encodeMany codeEncoding
      (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) = some values := by
  let state := LocalState.live env code queue mailbox
  obtain ⟨a, ha⟩ := rule_encoding_exists env code valid queue mailbox .self
  obtain ⟨b, hb⟩ := rule_encoding_exists env code valid queue mailbox .send
  obtain ⟨c, hc⟩ := rule_encoding_exists env code valid queue mailbox .receive
  obtain ⟨d, hd⟩ := rule_encoding_exists env code valid queue mailbox .returnValue
  obtain ⟨e, he⟩ := rule_encoding_exists env code valid queue mailbox .handle
  have ha' := branchesEncoding_to_many codeEncoding (applyRule .self state) a ha
  have hb' := branchesEncoding_to_many codeEncoding (applyRule .send state) b hb
  have hc' := branchesEncoding_to_many codeEncoding (applyRule .receive state) c hc
  have hd' := branchesEncoding_to_many codeEncoding (applyRule .returnValue state) d hd
  have he' := branchesEncoding_to_many codeEncoding (applyRule .handle state) e he
  refine ⟨a ++ (b ++ (c ++ (d ++ e))), ?_⟩
  simp [Lynx.Shen.RootStepSpec.run, rootRules, encodeMany_append, ha', hb', hc', hd', he', state]

/-- Portable choice replay consults the checked dispatcher, then follows the
corresponding typed choice and validates its typed event. It blocks on malformed
outputs; the concrete Shen event parser remains outside this theorem. -/
@[expose] public def sourceReplay : Nat → LocalState → List Choice → Option LocalState
  | _, state, [] => some state
  | 0, _, _ :: _ => none
  | _ + 1, .stopped .., _ :: _ => none
  | fuel + 1, .live env code queue mailbox, choice :: rest => do
    let .list encoded ← runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) | none
    let _ ← encoded[choice.index]?
    let (actual, next) ← (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[choice.index]?
    if actual = choice.action then sourceReplay fuel next rest else none

/-- Source-gated replay agrees with the previously proved generated-rule replay
for all literal-code states, fuels and portable choices. -/
public theorem sourceReplay_eq (fuel : Nat) (state : LocalState) (valid : LiteralState state)
    (choices : List Choice) : sourceReplay fuel state choices = Lynx.Shen.GeneratedRootReplay.replay fuel state choices := by
  induction choices generalizing fuel state with
  | nil => cases fuel <;> rfl
  | cons choice rest ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases state with
      | stopped env queue mailbox value =>
        simp [sourceReplay, Lynx.Shen.GeneratedRootReplay.replay, Lynx.Shen.RootStepSpec.run,
          rootRules, applyRule]
      | live env code queue mailbox =>
        obtain ⟨values, hvalues⟩ := encoded_steps_exists env code valid queue mailbox
        have hd : runDispatchSource (modeledCall (4 * mailbox.length + 28))
            (liveEncoding env code queue mailbox) = some (.list values) := by
          rw [← composed_steps env code valid queue mailbox, hvalues]
          rfl
        cases hs : (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox))[choice.index]? with
        | none => simp [sourceReplay, Lynx.Shen.GeneratedRootReplay.replay, hd, hs]
        | some pair =>
          rcases pair with ⟨actual, next⟩
          obtain ⟨value, hv, _encodedChoice⟩ := encodeMany_get codeEncoding
            (Lynx.Shen.RootStepSpec.run rootRules (.live env code queue mailbox)) values
            choice.index (actual, next) hvalues hs
          simp only [sourceReplay, Lynx.Shen.GeneratedRootReplay.replay, hd, hs]
          by_cases equal : actual = choice.action
          · have member : (actual, next) ∈ Lynx.Shen.SingleRootSourceModel.sourceSteps (.live env code queue mailbox) := by
              rw [← Lynx.Shen.GeneratedRootReplay.generated_steps_eq (.live env code queue mailbox) valid]
              exact List.mem_of_getElem? hs
            have safe := LiteralCode.safe valid env
            have fragment := Lynx.Shen.SingleRootSourceModel.sourceStep_fragment safe
              (Lynx.Shen.SingleRootSourceModel.AtomCode.head (LiteralCode.atoms valid))
              queue mailbox actual next member
            have nextValid : LiteralState next := FragmentStep.literal fragment valid
            simp [equal, hv, ih fuel next nextValid]
          · simp [equal]

/-- A terminal source-gated model replay transports to an actual Lynx run of
the established closed single-root translation. -/
public theorem sourceReplay_reaches (message pattern result : String) (fuel : Nat) (choices : List Choice)
    (env : Env) (queue mailbox : List Value) (value : Value)
    (checked : sourceReplay fuel (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) choices = some (.stopped env queue mailbox value)) :
    Lynx.reachable (Lynx.Shen.SingleRootCore.translated message pattern result)
      (.ok (Lynx.Shen.ConcurrentRefinement.term value)) := by
  have valid : LiteralState (.live [] [.self "$self", .send "$send" (.literal (.pid 0))
      (.literal (.atom message)), .receive "$receive" (.equals (.literal (.atom pattern))),
      .returnValue (.literal (.atom result))] [] []) :=
    .self _ _ (.send _ _ _ (.receive _ _ _ (.returnValue _)))
  rw [sourceReplay_eq fuel _ valid choices] at checked
  exact Lynx.Shen.GeneratedRootReplay.replay_reaches message pattern result fuel choices env queue mailbox value checked

end Lynx.Shen.GeneratedShenSyntax
