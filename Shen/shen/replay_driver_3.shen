(define cr.next
  Step Steps More Goal Fuel ->
    (cr.step-route (crg.decision false true (cr.step-found? Step) true true) Step Steps More Goal Fuel))
