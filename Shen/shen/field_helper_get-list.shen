(define sd.get-list
  Key [[Key Value] | _] -> Value
  Key [_ | More] -> (sd.get-list Key More)
  _ _ -> missing)
