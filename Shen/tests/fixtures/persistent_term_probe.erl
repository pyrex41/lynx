-module(persistent_term_probe).
-export([run/0, queued_signal/0]).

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
