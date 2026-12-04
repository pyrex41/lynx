(define scx.single-candidate
  Input "ensures" [["Elixir.SelfKillProofsTest.laws" "self_kill_is_final" 0 [self-kill-all-runs 2 64]]] ->
    (scx.source-compare [(lj.decode-json Input) (lj.decode-json (scx.single-snapshot 0))])
  _ _ _ -> [rejected])
