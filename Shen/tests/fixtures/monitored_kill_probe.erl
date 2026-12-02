-module(monitored_kill_probe).
-export([run/0, canonical/0]).
run() ->
    _ = spawn_monitor(fun() ->
        erlang:exit(self(), kill),
        self() ! survived
    end),
    Message = receive Item -> Item end,
    Message.
canonical() ->
    case run() of
        {'DOWN', Reference, process, Pid, killed}
          when is_reference(Reference), is_pid(Pid) ->
            {'DOWN', killed};
        Other ->
            {unexpected, Other}
    end.
