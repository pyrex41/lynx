\\ Single-root transition replay shared by the diagnostic and law checkers.
\\ Each portable step supplies the zero-based choice and expected event.
\\ Only indices 0 and 1 and the root-only atom events of the verified slice
\\ are accepted. Bounds, terminal status and return value are checked.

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
