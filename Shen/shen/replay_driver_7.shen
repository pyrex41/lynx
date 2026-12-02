(define cr.selected
  Selected Event More Goal Fuel ->
    (cr.selection-route (crg.decision false true true (cr.transition-found? Selected)
      (cr.event-matches? Selected Event)) Selected More Goal Fuel))
