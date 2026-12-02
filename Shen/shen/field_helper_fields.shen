(define sd.fields?
  [jo Entries] Allowed -> (sd.keys-ok Entries Allowed [])
  _ _ -> false)
