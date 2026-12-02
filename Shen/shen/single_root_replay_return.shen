(define crg.root-return
  [configuration 1 [[process 0 Env [[return [literal [atom Result]]]] Queue Mailbox running]]] ->
    [[transition [exit 0 [atom Result]] [configuration 1
      [[process 0 Env [] Queue Mailbox [done [atom Result]]]]]]]
  _ -> [])
