-module(exit_send_race_probe).
-export([run/0, canonical/0]).
run() ->
    Parent = self(),
    Pair = spawn_monitor(fun() ->
        erlang:send(Parent, ready),
        receive go ->
            erlang:send(Parent, go_ack),
            receive hold ->
                erlang:send(Parent, hold_ack),
                receive never -> ok end
            end
        end
    end),
    Pid = erlang:element(1, Pair),
    Ready = receive ReadyValue -> ReadyValue end,
    _ = erlang:send(Pid, go),
    GoAck = receive GoValue -> GoValue end,
    _ = erlang:send(Pid, hold),
    HoldAck = receive HoldValue -> HoldValue end,
    _ = erlang:exit(Pid, kill),
    Down = receive Item -> Item end,
    {Ready, GoAck, HoldAck, Down}.
canonical() ->
    case run() of
        {ready, go_ack, hold_ack, {'DOWN', Reference, process, Pid, killed}}
          when is_reference(Reference), is_pid(Pid) ->
            {ready, go_ack, hold_ack, {'DOWN', killed}};
        Other ->
            {unexpected, Other}
    end.
