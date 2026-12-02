(define crg.steps
  State -> (append (crg.root-self State) (append (crg.root-send State) (append (crg.root-receive State) (append (crg.root-return State) (append (crg.root-handle State) []))))))
