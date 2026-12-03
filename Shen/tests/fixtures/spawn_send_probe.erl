-module(spawn_send_probe).
-export([run/0]).

run() ->
    Parent = self(),
    spawn(fun() -> Parent ! hello end),
    receive
        hello -> true
    end.
