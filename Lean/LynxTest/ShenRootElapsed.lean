module

import Lynx.Shen.RootElapsed

open Lynx Lynx.Concurrent Lynx.Shen.SingleRootCore Lynx.Shen.RootElapsed

example (message result : String) :
    Lynx.concurrent (translated message message result) (.ok (.atom result)) :=
  matching_concurrent message result

#print axioms Lynx.Shen.RootElapsed.checked_concurrent
#print axioms Lynx.Shen.RootElapsed.matching_concurrent
#print axioms Lynx.Shen.RootElapsed.decoded_matching_concurrent
