import LynxTest.ProofAudit

/-!
An abstract mailbox conservation audit, not a simulation of the scheduler or OTP.
The pending list records the two isolated sources in their eventual send order;
each send removes exactly its head. Receives are unguarded and consume the FIFO
head. Waiting and unrelated scheduler steps are represented by stuttering.
-/
namespace LynxTest.TwoWorkerMailboxAudit

structure State where
  received : List Int
  mailbox : List Int
  pending : List Int

inductive Step : State → State → Prop
  | send (r q p : List Int) (v : Int) :
      Step ⟨r, q, v :: p⟩ ⟨r, q ++ [v], p⟩
  | receive (r q p : List Int) (v : Int) :
      Step ⟨r, v :: q, p⟩ ⟨r ++ [v], q, p⟩
  | wait (s : State) : Step s s

def Conserved (s : State) : Prop :=
  (s.received ++ s.mailbox ++ s.pending).Perm [1, 2]

theorem step_conserved {s t : State} (h : Step s t) (inv : Conserved s) :
    Conserved t := by
  cases h with
  | send r q p v =>
    simp only [Conserved] at inv ⊢
    simpa [List.append_assoc] using inv
  | receive r q p v =>
    simpa [Conserved, List.append_assoc] using inv
  | wait => exact inv

inductive Runs : State → State → Prop
  | refl (s) : Runs s s
  | next {s t u} : Runs s t → Step t u → Runs s u

theorem runs_conserved {s t : State} (h : Runs s t) (inv : Conserved s) :
    Conserved t := by
  induction h with
  | refl => exact inv
  | next _ step ih => exact step_conserved step ih

theorem two_receives {s : State} (inv : Conserved s)
    (h : s.received = [a, b]) :
    (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) ∧ a + b = 3 := by
  have len := inv.length_eq
  simp only [h, List.length_append, List.length_cons, List.length_nil] at len
  have hm : s.mailbox = [] := List.length_eq_zero_iff.mp (by omega)
  have hp : s.pending = [] := List.length_eq_zero_iff.mp (by omega)
  have perm : ([a, b] : List Int).Perm [1, 2] := by
    simpa [Conserved, h, hm, hp] using inv
  have one : (1 : Int) = a ∨ 1 = b := by
    have := perm.mem_iff.mpr (show (1 : Int) ∈ [1, 2] by simp)
    simpa using this
  have two : (2 : Int) = a ∨ 2 = b := by
    have := perm.mem_iff.mpr (show (2 : Int) ∈ [1, 2] by simp)
    simpa using this
  rcases one with ha | hb <;> rcases two with hc | hd <;> omega

theorem original_workers (order : List Int) (ordering : order.Perm [1, 2])
    {s : State} (run : Runs ⟨[], [], order⟩ s)
    (receives : s.received = [a, b]) :
    (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) ∧ a + b = 3 := by
  apply two_receives (runs_conserved run ?_) receives
  simpa [Conserved] using ordering

-- Both sends precede the first receive.
example : Runs ⟨[], [], [1, 2]⟩ ⟨[1, 2], [], []⟩ := by
  have h₁ : Runs ⟨[], [], [1, 2]⟩ ⟨[], [1], [2]⟩ :=
    .next (.refl _) (.send _ _ _ _)
  have h₂ : Runs ⟨[], [], [1, 2]⟩ ⟨[], [1, 2], []⟩ :=
    .next h₁ (.send _ _ _ _)
  have h₃ : Runs ⟨[], [], [1, 2]⟩ ⟨[1], [2], []⟩ :=
    .next h₂ (.receive _ _ _ _)
  exact .next h₃ (.receive _ _ _ _)

-- The second send is delayed until after the first successful receive.
example : Runs ⟨[], [], [2, 1]⟩ ⟨[2, 1], [], []⟩ := by
  have h₁ : Runs ⟨[], [], [2, 1]⟩ ⟨[], [2], [1]⟩ :=
    .next (.refl _) (.send _ _ _ _)
  have h₂ : Runs ⟨[], [], [2, 1]⟩ ⟨[2], [], [1]⟩ :=
    .next h₁ (.receive _ _ _ _)
  have h₃ : Runs ⟨[], [], [2, 1]⟩ ⟨[2], [1], []⟩ :=
    .next h₂ (.send _ _ _ _)
  exact .next h₃ (.receive _ _ _ _)

end LynxTest.TwoWorkerMailboxAudit

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.TwoWorkerMailboxAudit
  LynxTest.ProofAudit.checkDeclaration ``LynxTest.TwoWorkerMailboxAudit.original_workers
