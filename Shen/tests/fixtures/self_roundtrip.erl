-module(lynx_self_roundtrip).
-export([run/0]).
run() -> self() ! hello, receive hello -> hello end.
