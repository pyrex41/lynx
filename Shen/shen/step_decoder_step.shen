(define cr.step Node -> (if (sd.fields? Node ["index" "event" ] ) (cr.step-values (cr.index (sd.get Node "index" ) ) (cr.event (sd.get Node "event" ) ) ) invalid ) )
