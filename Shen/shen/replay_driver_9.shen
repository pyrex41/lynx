(define cr.finished
  [configuration _ [[process 0 _ _ _ _ [done [atom Actual]]]]] Goal ->
    (if (crg.atom-goal Actual Goal) [witness] [rejected not-terminal-or-goal])
  _ _ -> [rejected not-terminal-or-goal])
