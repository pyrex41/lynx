(define cr.step-route
  continue-step [found Index Event] Steps More Goal Fuel ->
    (cr.selected (crg.pick Index Steps) Event More Goal Fuel)
  invalid-step _ _ _ _ _ -> [rejected invalid-step]
  _ _ _ _ _ _ -> [rejected invalid-step])
