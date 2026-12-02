module

public import Lynx.Shen.GeneratedDriverProof
public import Lynx.Shen.GeneratedSourceReplay

namespace Lynx.Shen.GeneratedShenSyntax

/-- The source-linked nonlinear event pattern agrees with equality of every
pair of typed events admitted by the portable event decoder's grammar. -/
public theorem source_portable_event_exact (external : String → List SValue → Option SValue)
    (fuel : Nat) (actual expected : PortableEvent) (next : SValue) :
    runDriverSource external (fuel + 2) "cr.event-matches?"
      [.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, next]],
        portableEventEncoding expected] =
      some (boolValue (decide (portableEventMeaning actual = portableEventMeaning expected))) := by
  by_cases equal : actual = expected
  · subst expected
    have h : samePortableEvent (portableEventEncoding actual) (portableEventEncoding actual) = true := by
      rw [samePortableEvent_exact]
      simp
    simpa [boolValue] using source_event_match external fuel (portableEventEncoding actual) next h
  · have h : samePortableEvent (portableEventEncoding actual) (portableEventEncoding expected) = false := by
      rw [samePortableEvent_exact]
      simp [equal]
    have meaningNot : portableEventMeaning actual ≠ portableEventMeaning expected := by
      intro he
      exact equal ((portableEventMeaning_injective actual expected).mp he)
    simpa [boolValue, meaningNot] using source_event_mismatch external fuel
      (portableEventEncoding actual) (portableEventEncoding expected) next h

/-- Any encodable portable branch contains the same portable event in its
transition representation. -/
public theorem encodeOne_portable (event : PortableEvent) (next : Lynx.Shen.SingleRootSimulation.LocalState)
    (encoded : SValue) (h : encodeOne codeEncoding (portableEventMeaning event, next) = some encoded) :
    ∃ nextEncoded, encoded = .list [.symbol "transition", portableEventEncoding event, nextEncoded] := by
  cases event <;> cases next <;>
    simp_all [encodeOne, branchEncoding, portableEventMeaning, portableEventEncoding, valueEncoding] <;>
    subst encoded <;> exact ⟨_, rfl⟩

/-- A selected source-dispatch branch has the typed event encoding, and the
actual source-linked event matcher gives precisely the typed comparison. -/
public theorem source_selected_event_exact
    (env : Lynx.Shen.SingleRootSimulation.Env) (code : List Lynx.Shen.ConcurrentMachine.Instruction)
    (valid : Lynx.Shen.RootStepSpec.LiteralCode code)
    (queue mailbox : List Lynx.Shen.ConcurrentMachine.Value) (index : Nat)
    (actual expected : PortableEvent) (next : Lynx.Shen.SingleRootSimulation.LocalState)
    (chosen : (Lynx.Shen.RootStepSpec.run Lynx.Shen.SingleRootReplayGenerated.rootRules
      (.live env code queue mailbox))[index]? = some (portableEventMeaning actual, next))
    (external : String → List SValue → Option SValue) (fuel : Nat) :
    ∃ values nextEncoded,
      runDispatchSource (modeledCall (4 * mailbox.length + 28)) (liveEncoding env code queue mailbox) =
        some (.list values) ∧
      values[index]? = some (.list [.symbol "transition", portableEventEncoding actual, nextEncoded]) ∧
      runDriverSource external (fuel + 2) "cr.event-matches?"
        [.list [.symbol "found", .list [.symbol "transition", portableEventEncoding actual, nextEncoded]],
          portableEventEncoding expected] =
        some (boolValue (decide (portableEventMeaning actual = portableEventMeaning expected))) := by
  obtain ⟨values, hvalues⟩ := encoded_steps_exists env code valid queue mailbox
  have dispatch : runDispatchSource (modeledCall (4 * mailbox.length + 28))
      (liveEncoding env code queue mailbox) = some (.list values) := by
    rw [← composed_steps env code valid queue mailbox, hvalues]
    rfl
  obtain ⟨encoded, hselected, hencoding⟩ := encodeMany_get codeEncoding
    (Lynx.Shen.RootStepSpec.run Lynx.Shen.SingleRootReplayGenerated.rootRules (.live env code queue mailbox))
    values index (portableEventMeaning actual, next) hvalues chosen
  obtain ⟨nextEncoded, shape⟩ := encodeOne_portable actual next encoded hencoding
  subst encoded
  exact ⟨values, nextEncoded, dispatch, hselected, source_portable_event_exact external fuel actual expected nextEncoded⟩

end Lynx.Shen.GeneratedShenSyntax
