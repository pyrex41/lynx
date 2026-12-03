-module(zero_timer_roundtrip).
-export([run/0]).

run() ->
    Self = self(),
    erlang:send_after(0, Self, tick),
    receive tick -> true end.
