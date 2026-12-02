-module(exit_send_interleaving_probe).
-export([run/0, canonical/0]).
run() ->
    Parent = self(),
    Pair = spawn_monitor(fun() ->
        erlang:send(Parent, ready),
        receive go -> receive before_exit -> ok end end
    end),
    Pid = erlang:element(1, Pair),
    Relay = spawn(fun() ->
        receive release ->
            erlang:send(Pid, go),
            erlang:send(Parent, ack)
        end
    end),
    _ = receive Ready -> Ready end,
    _ = erlang:send(Relay, release),
    Ack = receive AckValue -> AckValue end,
    _ = erlang:send(Pid, before_exit),
    _ = erlang:exit(Pid, kill),
    Down = receive Item -> Item end,
    {Ack, Down}.
canonical() ->
    case run() of
        {ack, {'DOWN', Reference, process, Pid, Reason}}
          when is_reference(Reference), is_pid(Pid) ->
            {'DOWN', Reason};
        Other ->
            {unexpected, Other}
    end.
