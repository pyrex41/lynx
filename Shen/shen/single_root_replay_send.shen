(define crg.root-send
  [configuration 1 [[process 0 Env [[send Name [literal [pid 0]] [literal [atom Message]]] | More] Queue Mailbox running]]] ->
    [[transition [send 0 0 [atom Message]] [configuration 1
      [[process 0 [[Name [atom Message]] | Env] More (append Queue [[signal 0 [atom Message]]]) Mailbox running]]]]]
  _ -> [])
