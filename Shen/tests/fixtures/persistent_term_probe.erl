-module(persistent_term_probe).
-export([run/0, queued_signal/0, racing_puts/0, killed_while_staged/0]).

run() ->
    Parent = self(),
    persistent_term:put(lynx_probe_key, visible),
    _ = spawn(fun() ->
        Value = persistent_term:get(lynx_probe_key, missing),
        erlang:send(Parent, Value)
    end),
    Value = receive Message -> Message end,
    Erased = persistent_term:erase(lynx_probe_key),
    AfterErase = persistent_term:get(lynx_probe_key, missing),
    {Value, Erased, AfterErase}.

queued_signal() ->
    Parent = self(),
    _ = spawn(fun() -> erlang:send(Parent, queued) end),
    persistent_term:put(lynx_queued_key, queued),
    Message = receive Value -> Value end,
    persistent_term:erase(lynx_queued_key),
    Message.

racing_puts() ->
    Parent = self(),
    _ = persistent_term:erase(lynx_racing_key),
    _ = spawn(fun() ->
        persistent_term:put(lynx_racing_key, one),
        erlang:send(Parent, done)
    end),
    _ = spawn(fun() ->
        persistent_term:put(lynx_racing_key, two),
        erlang:send(Parent, done)
    end),
    _ = receive First -> First end,
    _ = receive Second -> Second end,
    persistent_term:get(lynx_racing_key, missing).

killed_while_staged() ->
    _ = persistent_term:erase(lynx_killed_key),
    Parent = self(),
    Pair = spawn_monitor(fun() ->
        Value = {lists:seq(1, 50000), published},
        erlang:send(Parent, ready),
        persistent_term:put(lynx_killed_key, Value),
        receive _ -> ok end
    end),
    Pid = erlang:element(1, Pair),
    _ = receive ready -> ready end,
    _ = receive Value -> Value after 0 -> timeout end,
    _ = erlang:exit(Pid, kill),
    _ = receive Down -> Down end,
    Before = persistent_term:get(lynx_killed_key, {empty, missing}),
    After = persistent_term:get(lynx_killed_key, {empty, missing}),
    {erlang:element(2, Before), erlang:element(2, After)}.
