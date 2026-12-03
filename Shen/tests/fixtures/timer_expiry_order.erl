-module(timer_expiry_order).
-export([start_timer_shape/0, send_after_shape/0, expiry_first/0,
         cancel_race/0, delivery_before_cancel/0]).

%% OTP's two timer BIFs return different handles and deliver different
%% messages. Keep their observations separate in this diagnostic fixture.
start_timer_shape() ->
    Timer = erlang:start_timer(0, self(), payload),
    {is_reference(Timer), receive Message -> Message end}.

send_after_shape() ->
    Timer = erlang:send_after(0, self(), payload),
    {is_reference(Timer), receive Message -> Message end}.

%% Receiving the delivery is an explicit barrier: cancellation is after expiry.
expiry_first() ->
    Timer = erlang:start_timer(0, self(), payload),
    Message = receive Delivered -> Delivered end,
    {Message, erlang:cancel_timer(Timer)}.

%% The armed message is a barrier between timer creation and cancellation.
%% With delay zero either expiry or cancellation can win; neither is assumed.
cancel_race() ->
    Parent = self(),
    Worker = spawn(fun() ->
        Timer = erlang:start_timer(0, Parent, payload),
        Parent ! {armed, Timer}
    end),
    receive {armed, Timer} ->
        Canceled = erlang:cancel_timer(Timer),
        {Worker, Canceled, receive Message -> Message after 0 -> timeout end}
    end.

%% A second barrier establishes delivery before cancellation, independently
%% of scheduler timing.
delivery_before_cancel() ->
    Timer = erlang:start_timer(0, self(), payload),
    Message = receive Delivered -> Delivered end,
    Canceled = erlang:cancel_timer(Timer),
    {Message, Canceled}.
