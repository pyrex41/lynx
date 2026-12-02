(define cr.start-route
  terminal [] State Goal _ -> (cr.finished State Goal)
  fuel [_ | _] _ _ _ -> [rejected fuel]
  continue-step [Step | More] State Goal Fuel ->
    (cr.next (cr.step Step) (crg.steps State) More Goal Fuel)
  _ _ _ _ _ -> [rejected invalid-certificate])
