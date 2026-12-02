(define sc.reraise
  [ev-exception Class _] Reason -> [error Class Reason]
  _ _ -> [blocked "reraise requires a known raw exception token"])
