(define scx.source-compare
  [Input Expected] -> (if (= Input Expected) [candidate-only all-runs] [rejected])
  _ -> [])
