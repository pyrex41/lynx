(define crg.pick
  0 [Item | _] -> [found Item]
  1 [_ Item | _] -> [found Item]
  _ _ -> missing)
