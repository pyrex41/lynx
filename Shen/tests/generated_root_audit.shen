\\ Test-only adapter for comparing generated root rules with cc.steps.
(define gra.record
  [configuration _ Processes] State -> [(crg.steps State) (cc.finished? Processes)])
(define gra.records
  [] -> []
  [State | More] -> [(gra.record State State) | (gra.records More)])
