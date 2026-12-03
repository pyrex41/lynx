-module(lynx_closed_true_generated).
-export([run/0]).
run() -> self() ! true, receive true -> true end.
