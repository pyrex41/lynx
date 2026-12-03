module

public import LynxTest.ShenSelfKillReconstruct
public import Lynx.Shen.ReplayTransport
meta import Lynx.Shen.ReplayTransport
meta import Lean
meta import LynxTest.ShenSelfKillBinding
meta import LynxTest.ProofAudit

/-! Strict modeled-transport validation, isolated from production admission.
The snapshot is obtained at elaboration from the captured fixture; the byte
parser and fixture provenance remain external obligations. -/
@[expose] public section
namespace LynxTest.ShenSelfKillComplete

open Lynx.Shen.ReplayTransport

deriving instance DecidableEq for Value, Items, Entries
deriving instance DecidableEq for Wire

meta section
open Lean Elab Term

/-- Reify parsed fixture data into the existing structural transport model.
This elaboration-time conversion is intentionally outside the theorem about
the pure checker. -/
public partial def reifyJson : Lean.Json → Lean.Expr
  | .null => mkConst ``Value.null
  | .bool true => mkConst ``Value.true
  | .bool false => mkConst ``Value.false
  | .str s => mkApp (mkConst ``Value.text) (toExpr s)
  | .num n => mkApp (mkConst ``Value.integer) (toExpr (Lean.Json.compress (.num n)))
  | .arr xs =>
      mkApp (mkConst ``Value.array) <|
        xs.toList.foldr (fun value rest =>
          mkApp2 (mkConst ``Items.cons) (reifyJson value) rest) (mkConst ``Items.nil)
  | .obj fields =>
      mkApp (mkConst ``Value.object) <|
        fields.toList.foldr (fun (key, value) rest =>
          mkApp3 (mkConst ``Entries.cons) (toExpr key) (reifyJson value) rest)
          (mkConst ``Entries.nil)

elab "capturedSelfKillTransport" : term => do
  match ShenSelfKillBinding.captured with
  | .error error => throwError "self-kill capture did not parse: {error}"
  | .ok json => pure (reifyJson (ShenSelfKillBinding.normalize json))
end

/-- A complete span-free structural transport value for the captured request,
including all files, both entries, guards, expected predicates and options. -/
def snapshot : Value := capturedSelfKillTransport

/-- Structural projections over modeled transport, without involving a byte
parser or native implementation. -/
def field (key : String) : Entries → Option Value
  | .nil => none
  | .cons name value rest => if key = name then some value else field key rest

def item : Nat → Items → Option Value
  | _, .nil => none
  | 0, .cons value _ => some value
  | n + 1, .cons _ rest => item n rest

inductive PathPart where
  | key (name : String)
  | index (n : Nat)

def project : Value → List PathPart → Option Value
  | value, [] => some value
  | .object fields, .key key :: rest => (field key fields).bind fun next => project next rest
  | .array items, .index index :: rest => (item index items).bind fun next => project next rest
  | _, _ => none

def exitPath : List PathPart :=
  [.key "files", .index 0, .key "contents", .index 1, .key "body", .key "body",
   .key "computation"]

def guardPath : List PathPart :=
  [.key "files", .index 0, .key "contents", .index 0, .key "body", .key "body",
   .key "body", .key "body", .key "body", .key "cases", .index 1, .key "guard"]

def entryPath (index : Nat) : List PathPart :=
  [.key "files", .index 1, .key "contents", .index 0, .key "entries", .index index]

def captureVariable : Value :=
  .object (.cons "kind" (.text "var") (.cons "name" (.text "cap1") .nil))

/-- The complete captured closure entry, including capture, target, purity,
and its argument/body structure. -/
def closureEntry (name : String) : Value :=
  .object (.cons "args" (.array .nil)
    (.cons "body" (.object (.cons "args" (.array (.cons captureVariable .nil))
      (.cons "kind" (.text "remote_call")
      (.cons "module" (.text "Elixir.SelfKillProofsTest")
      (.cons "name" (.text name)
      (.cons "purity" (.text "concurrent") .nil))))))
    (.cons "captures" (.array (.cons captureVariable .nil))
    (.cons "module" (.text "Elixir.SelfKillProofsTest")
    (.cons "name" (.text name)
    (.cons "purity" (.text "concurrent") .nil))))))

theorem snapshot_exit_node :
    project snapshot exitPath = some ShenSelfKillSyntax.exitCall := by rfl

theorem snapshot_guard_node :
    project snapshot guardPath = some ShenSelfKillSyntax.guardCall := by rfl

theorem snapshot_kill_entry :
    project snapshot (entryPath 0) = some (closureEntry "-self_kill/0-fun-0-") := by rfl

theorem snapshot_signal_entry :
    project snapshot (entryPath 1) = some (closureEntry "-self_signal/0-fun-0-") := by rfl

/-- A conservative pure shape checker: no non-span input field is discarded.
Object and array order, keys, primitive types and integer lexemes are exact. -/
def check (input : Value) : Bool := decide (input = snapshot)

theorem check_exact (input : Value) (accepted : check input = true) :
    input = snapshot := by
  simpa [check] using accepted

theorem check_complete : check snapshot = true := by simp [check]

theorem changed_rejected (input : Value) (changed : input ≠ snapshot) :
    check input = false := by
  simp [check, changed]

theorem checked_parts (input : Value) (accepted : check input = true) :
    project input exitPath = some ShenSelfKillSyntax.exitCall ∧
    project input guardPath = some ShenSelfKillSyntax.guardCall ∧
    project input (entryPath 0) = some (closureEntry "-self_kill/0-fun-0-") ∧
    project input (entryPath 1) = some (closureEntry "-self_signal/0-fun-0-") := by
  rw [check_exact input accepted]
  exact ⟨snapshot_exit_node, snapshot_guard_node, snapshot_kill_entry, snapshot_signal_entry⟩

open LynxTest.ShenSelfKillReconstruct

/-- This selector returns the typed reconstruction only for the complete
modeled shape, not just the two previously checked call nodes. -/
def decodeComplete (input : Value) : Option (Code Lynx.Term × Lynx.Term.FunTable) :=
  if check input then some (expectation, reconstructedTable) else none

theorem snapshot_decodes :
    decodeComplete snapshot = some (expectation, reconstructedTable) := by
  simp [decodeComplete, check_complete]

theorem decode_exact (input : Value) (code : Code Lynx.Term) (table : Lynx.Term.FunTable)
    (accepted : decodeComplete input = some (code, table)) :
    input = snapshot ∧ code = expectation ∧ table = reconstructedTable := by
  simp only [decodeComplete] at accepted
  split at accepted
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at accepted
    exact ⟨check_exact input h, accepted.1.symm, accepted.2.symm⟩
  · contradiction

theorem decode_all_runs (input : Value) (code : Code Lynx.Term) (table : Lynx.Term.FunTable)
    (accepted : decodeComplete input = some (code, table)) :
    Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch code) table 2)
      (.ok (.atom "true")) := by
  obtain ⟨_, rfl, rfl⟩ := decode_exact input code table accepted
  exact reconstructed_all_runs

/-- Under a byte round-trip hypothesis, two encodings that are the same
transport value cannot hide any changed field. -/
theorem wire_no_hidden_change {Bytes : Type} (bytes : String → Bytes)
    (unbytes : Bytes → String) (roundtrip : ∀ s, unbytes (bytes s) = s)
    (input : Value) (sameWire : encode bytes input = encode bytes snapshot) :
    input = snapshot :=
  encode_injective bytes unbytes roundtrip input snapshot sameWire

/-- Acceptance fixes the entire encoded transport, not merely selected fields. -/
theorem accepted_wire_exact {Bytes : Type} (bytes : String → Bytes)
    (input : Value) (accepted : check input = true) :
    encode bytes input = encode bytes snapshot := by
  rw [check_exact input accepted]

/-- The exact selector may equivalently compare encoded structural terms,
before any native JSON decoding. -/
def checkWire {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) : Bool :=
  decide (input = encode bytes snapshot)

theorem checkWire_encode {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (unbytes : Bytes → String) (roundtrip : ∀ s, unbytes (bytes s) = s)
    (input : Value) :
    checkWire bytes (encode bytes input) = check input := by
  by_cases h : input = snapshot
  · subst input
    simp [checkWire, check]
  · have hw : encode bytes input ≠ encode bytes snapshot := by
      intro equal
      exact h (encode_injective bytes unbytes roundtrip input snapshot equal)
    simp [checkWire, check, h, hw]

/-- The modeled selector agrees for Lean's actual UTF-8 encoding, without a
round-trip assumption supplied by its caller. -/
theorem checkWire_utf8 (input : Value) :
    checkWire String.toByteArray (encode String.toByteArray input) = check input :=
  checkWire_encode String.toByteArray String.fromUTF8Lossy utf8_roundtrip input

/-- A checked encoded value is exactly the snapshot's encoded value. -/
theorem checkWire_exact {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (accepted : checkWire bytes input = true) :
    input = encode bytes snapshot := by
  simpa [checkWire] using accepted

/-- The modeled encoded-term selector is kept distinct from the native Shen
probe. Only the former has this kernel-checked all-runs consequence. -/
def decodeWire {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) : Option (Code Lynx.Term × Lynx.Term.FunTable) :=
  if checkWire bytes input then some (expectation, reconstructedTable) else none

theorem decodeWire_sound {Bytes : Type} [DecidableEq Bytes] (bytes : String → Bytes)
    (input : Wire Bytes) (code : Code Lynx.Term) (table : Lynx.Term.FunTable)
    (accepted : decodeWire bytes input = some (code, table)) :
    input = encode bytes snapshot ∧
      Lynx.concurrent (Lynx.apply (fun dispatch => denote dispatch code) table 2)
        (.ok (.atom "true")) := by
  simp only [decodeWire] at accepted
  split at accepted
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at accepted
    rcases accepted with ⟨rfl, rfl⟩
    exact ⟨checkWire_exact bytes input h, reconstructed_all_runs⟩
  · contradiction

#eval do
  unless check snapshot do
    throw <| IO.userError "complete transport snapshot was rejected"
  if check (.array .nil) then
    throw <| IO.userError "different complete transport was accepted"
  IO.println "Complete modeled transport accepted; changed root rejected"

end LynxTest.ShenSelfKillComplete

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.ShenSelfKillComplete
