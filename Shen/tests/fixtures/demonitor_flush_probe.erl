-module(demonitor_flush_probe).
-export([flush/0, without_flush/0, canonical_flush/0, canonical_without_flush/0]).

flush() -> run([flush, info]).
without_flush() -> run([info]).

canonical_flush() -> canonical(flush()).
canonical_without_flush() -> canonical(without_flush()).

run(Options) ->
    Parent = self(),
    Pair = spawn_monitor(fun() ->
        erlang:send(Parent, ready),
        receive release -> ok end
    end),
    Pid = erlang:element(1, Pair),
    Reference = erlang:element(2, Pair),
    Relay = spawn(fun() ->
        receive go ->
            erlang:send(Pid, release),
            erlang:send(Parent, ack)
        end
    end),
    _ = receive Ready -> Ready end,
    _ = erlang:send(Relay, go),
    _ = receive ack -> ack end,
    Active = erlang:demonitor(Reference, Options),
    Remaining = receive Message -> Message after 0 -> timeout end,
    {Active, Remaining}.

canonical({Active, timeout}) -> {Active, timeout};
canonical({Active, {'DOWN', Reference, process, Pid, Reason}})
  when is_reference(Reference), is_pid(Pid) ->
    {Active, {'DOWN', Reason}};
canonical(Other) -> {unexpected, Other}.
