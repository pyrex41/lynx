(define sc.stacktrace
  [ev-exception _ _] -> [ok [ev-nil]]
  _ -> [blocked "stacktrace requires a known exception token"])
