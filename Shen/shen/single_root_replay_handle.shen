(define crg.root-handle
  [configuration 1 [[process 0 Env Code [[signal 0 Message] | Queue] Mailbox running]]] ->
    [[transition [handle 0 0 Message] [configuration 1
      [[process 0 Env Code Queue (append Mailbox [Message]) running]]]]]
  _ -> [])
