(define sd.keys-ok
  [] _ _ -> true
  [[Key _] | More] Allowed Seen ->
    (and (string? Key)
      (and (element? Key Allowed)
        (and (not (element? Key Seen)) (sd.keys-ok More Allowed [Key | Seen]))))
  _ _ _ -> false)
