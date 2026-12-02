-module(monitored_spawn_probe).
-export([run/0, canonical/0]).
run() ->
    Parent = self(),
    _ = spawn_monitor(fun() ->
        erlang:send(Parent, before_msg),
        erlang:send(Parent, after_msg),
        ok
    end),
    First = receive Message1 -> Message1 end,
    Second = receive Message2 -> Message2 end,
    Down = receive Message3 -> Message3 end,
    {First, Second, Down}.

canonical() ->
    case run() of
        {First, Second, {'DOWN', _Reference, process, _Pid, Reason}} ->
            {First, Second, {'DOWN', Reason}}
    end.
