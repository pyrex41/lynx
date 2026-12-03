\\ Deliberately not loaded by the shipped checker. Returns only an inert
\\ candidate, never verified. The caller must supply the full normalized
\\ snapshot; this probe does not validate JSON parsing or theorem coverage.
(define scx.candidate
  Snapshot Input "ensures"
    [["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs]]] ->
      (if (= Snapshot Input)
        [candidate-only ["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0] all-runs]
        [rejected])
  _ _ _ _ -> [rejected])
