(define sc.eval-return
  [Value] -> (if (sc.has-exception-token? Value) [blocked "raw exception token escaped"] [ok Value])
  Values -> (if (sc.values-have-token? Values) [blocked "raw exception token escaped"] [values Values]))
