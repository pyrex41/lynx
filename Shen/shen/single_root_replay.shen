\\ Diagnostic single-root transition replay, not a certificate checker.
\\ Each portable step supplies the zero-based choice and expected event.
\\ Only indices 0 and 1 and the root-only atom events of the verified slice
\\ are accepted. Bounds, terminal status and return value are checked.

(define cr.event
  [ja ["self" [ji "0"]]] -> [found [self 0]]
  [ja ["send" [ji "0"] [ji "0"] [ja ["atom" Name]]]] ->
    (if (string? Name) [found [send 0 0 [atom Name]]] invalid)
  [ja ["handle" [ji "0"] [ji "0"] [ja ["atom" Name]]]] ->
    (if (string? Name) [found [handle 0 0 [atom Name]]] invalid)
  [ja ["receive" [ji "0"] [ja ["atom" Name]]]] ->
    (if (string? Name) [found [receive 0 [atom Name]]] invalid)
  [ja ["exit" [ji "0"] [ja ["atom" Name]]]] ->
    (if (string? Name) [found [exit 0 [atom Name]]] invalid)
  _ -> invalid)
(define cr.index
  [ji "0"] -> [found 0]
  [ji "1"] -> [found 1]
  _ -> invalid)
(define cr.pick
  0 [Item | _] -> [found Item]
  1 [_ Item | _] -> [found Item]
  _ _ -> missing)
(define cr.step
  Node ->
    (if (sd.fields? Node ["index" "event"])
      (cr.step-values (cr.index (sd.get Node "index")) (cr.event (sd.get Node "event"))) invalid))
(define cr.step-values
  [found Index] [found Event] -> [found Index Event]
  _ _ -> invalid)
(define cr.check
  [ok Code] Cert Fuel ->
    (if (and (sd.fields? Cert ["version" "goal" "trace"])
             (= (sd.get Cert "version") "single-root-replay-v1"))
      (cr.goal (sd.atom (sd.get Cert "goal")) (sd.get Cert "trace") (cc.start Code) Fuel)
      [rejected invalid-certificate])
  _ _ _ -> [rejected unsupported-source])
(define cr.goal
  [found Goal] [ja Trace] State Fuel -> (cr.replay Trace State Goal Fuel)
  _ _ _ _ -> [rejected invalid-certificate])
(define cr.replay
  [] State Goal _ -> (cr.finished State Goal)
  [_ | _] _ _ Fuel -> [rejected fuel] where (<= Fuel 0)
  [Step | More] State Goal Fuel ->
    (cr.next (cr.step Step) (cc.steps State) More Goal Fuel)
  _ _ _ _ -> [rejected invalid-certificate])
(define cr.next
  [found Index Event] Steps More Goal Fuel ->
    (cr.selected (cr.pick Index Steps) Event More Goal Fuel)
  _ _ _ _ _ -> [rejected invalid-step])
(define cr.selected
  [found [transition Event Next]] Event More Goal Fuel -> (cr.replay More Next Goal (- Fuel 1))
  _ _ _ _ _ -> [rejected transition-mismatch])
(define cr.finished
  [configuration _ [[process 0 _ _ _ _ [done [atom Goal]]]]] Goal -> [witness]
  _ _ -> [rejected not-terminal-or-goal])
