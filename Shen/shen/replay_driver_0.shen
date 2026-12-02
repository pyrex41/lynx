(define cr.replay
  Trace State Goal Fuel ->
    (cr.start-route (crg.decision (= Trace []) (> Fuel 0) true true true) Trace State Goal Fuel))
