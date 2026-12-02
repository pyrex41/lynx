(define crg.root-self
  [configuration 1 [[process 0 Env [[self Name] | More] Queue Mailbox running]]] ->
    [[transition [self 0] [configuration 1 [[process 0 [[Name [pid 0]] | Env] More Queue Mailbox running]]]]]
  _ -> [])
