# OTP process case pack

The replayable cases in `otp_concurrent_cases.json` were checked against
Erlang/OTP 27.3.4.1 (ERTS 15.2.7) and Erlang/OTP 29.1.2 (ERTS 17.1.1).
The pack covers
per-sender FIFO delivery, selective receive preserving an earlier unmatched
message, the two permitted first-message outcomes from competing senders, and
self-directed `erlang:exit/2` with ordinary, `normal`, and `kill` reasons. The self-exit
subset follows OTP's `erts/emulator/beam/bif.c` `send_exit_signal_bif`: a
self-targeting `exit/2` terminates the caller before return when it is not
trapping exits, and the `kill` reason is observed as `killed`. The non-self
cases model signals to nontrapping live targets: ordinary reasons terminate,
`normal` is ignored, `kill` becomes `killed`, and signals to already exited
targets are dropped while the BIF returns `true`. A sender/target race checks
both completion orders. Other targets and trap-exit behavior remain outside
this bounded model. The exploratory instruction handles earlier queued
message signals before a self-exit signal.
The audited source is
[`erts/emulator/beam/bif.c` at OTP-27.3.4.1](https://github.com/erlang/otp/blob/OTP-27.3.4.1/erts/emulator/beam/bif.c#L1410-L1534).
The receive-zero cases exercise the `Task.own` rule in
`Lean/Lynx/Concurrent.lean`: a zero timeout is enabled only after pending
non-inert signals are handled; receive scans the handled mailbox in order and
keeps nonmatching messages. They cover an empty mailbox, selecting the second
of two queued self-messages, and preserving a queued nonmatch for a later
receive. An exit signal queued while a process is in receive-zero is handled
before timeout as well. Monitored child return is split into termination and a
separate DOWN-delivery transition, matching Lean `State.terminate` followed by
its pending DOWN phase. The monitored-spawn cases check normal completion,
PID-derived distinct reference identities in this bounded model, and that the
child's earlier messages stay ahead of its DOWN in the parent mailbox.

Each case contains both a normal Erlang expression and the corresponding
closed `cc` instruction program. `test_concurrent.py` runs the OTP expression
and checks that its result belongs to the expected outcome set. Exhaustive
`cc.explore` scheduling must produce exactly that set of terminal results.
For self-exit, the modeled root corresponds to the monitored OTP child and
the result is its exit reason. OTP may schedule either competing sender first.
These finite checks leave the Core-to-model refinement to the proof audit.

Run from the repository root with the pinned executables:

```sh
LYNX_SHEN_HOST=/path/to/shen-jit \
LYNX_OTP=/path/to/otp/bin/erl \
PYTHONPATH=Shen/tests python3 -m unittest -v test_concurrent.OTPConcurrentCasePackTests
```
