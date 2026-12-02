(define cr.selection-route
  continue-step [found [transition _ Next]] More Goal Fuel ->
    (cr.replay More Next Goal (crg.decrement Fuel))
  mismatch _ _ _ _ -> [rejected transition-mismatch]
  _ _ _ _ _ -> [rejected transition-mismatch])
