(define crg.received
  [selected Message Remaining] Env Name More Queue Mailbox ->
    [[transition [receive 0 Message] [configuration 1
      [[process 0 [[Name Message] | Env] More Queue Remaining running]]]]]
  _ _ _ _ _ _ -> [])
