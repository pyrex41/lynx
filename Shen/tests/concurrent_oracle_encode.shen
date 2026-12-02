\\ Test-only JSON serialization for the fixed audit corpus. Corpus strings
\\ contain no JSON escapes; this is not a general-purpose JSON encoder.
(define ca.string
  Text -> (cn (n->string 34) (cn Text (n->string 34))))
(define ca.json
  [] -> "[]"
  [First | More] -> (cn "[" (cn (ca.items [First | More]) "]"))
  true -> "true"
  false -> "false"
  Value -> (if (number? Value) (str Value)
             (ca.string (if (string? Value) Value (str Value)))))
(define ca.items
  [Last] -> (ca.json Last)
  [First | More] -> (cn (ca.json First) (cn "," (ca.items More))))
(define ca.record
  [configuration _ Processes] State -> [(cc.steps State) (cc.finished? Processes)])
(define ca.records
  [] -> []
  [State | More] -> [(ca.record State State) | (ca.records More)])
