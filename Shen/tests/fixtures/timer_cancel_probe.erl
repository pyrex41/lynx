-module(timer_cancel_probe).
-export([run/0, fire_first/0, cross_process/0, target_exit/0, creator_exit/0]).

run() ->
    Reference = erlang:send_after(0, self(), fired),
    Canceled = erlang:cancel_timer(Reference),
    Message = receive Value -> Value after 0 -> timeout end,
    {Canceled, Message}.

fire_first() ->
    Reference = erlang:send_after(0, self(), fired),
    Message = receive Value -> Value end,
    Canceled = erlang:cancel_timer(Reference),
    {Canceled, Message}.

cross_process() ->
    Parent = self(),
    Pid = spawn(fun() ->
        Reference = receive Value when is_reference(Value) -> Value end,
        Canceled = erlang:cancel_timer(Reference),
        erlang:send(Parent, Canceled)
    end),
    Reference = erlang:send_after(0, Pid, fired),
    erlang:send(Pid, Reference),
    receive Result -> Result end.

target_exit() ->
    Pair = spawn_monitor(fun() -> receive finish -> ok end end),
    Pid = erlang:element(1, Pair),
    Reference = erlang:send_after(0, Pid, fired),
    erlang:send(Pid, finish),
    _ = receive Down -> Down end,
    erlang:cancel_timer(Reference).

creator_exit() ->
    Parent = self(),
    _ = spawn_monitor(fun() ->
        erlang:send_after(0, Parent, fired)
    end),
    _ = receive {'DOWN', _, process, _, normal} -> ok end,
    receive Message -> Message end.
