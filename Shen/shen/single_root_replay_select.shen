(define crg.select
  [] _ -> none
  [Message | More] Pattern ->
    (if (= Message Pattern) [selected Message More] (crg.keep (crg.select More Pattern) Message)))
