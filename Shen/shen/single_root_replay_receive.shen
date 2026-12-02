(define crg.root-receive
  [configuration 1 [[process 0 Env [[receive Name [equals [literal [atom Pattern]]]] | More] Queue Mailbox running]]] ->
    (crg.received (crg.select Mailbox [atom Pattern]) Env Name More Queue Mailbox)
  _ -> [])
