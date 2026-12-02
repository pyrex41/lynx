# Relayed cross-process exit race

`exit_send_interleaving_request.json` is the Core-to-JSON translation of
`exit_send_interleaving_probe.erl`, captured by
`capture_exit_send_interleaving_probe.exs` with Erlang/OTP 27.3.4.1
(ERTS 15.2.7). The source SHA-256 is
`130b22afc3ab22d7be1e63d09076a1c152d315878c84f8202357c6a423f8ac48`; the
request SHA-256 is
`fcecaa453bffb2f003c11965211476fd00ad0143eb3f3c5904bd146f7493ebac`.

The monitored child first waits for `go`. A separate relay process sends `go`
and then acknowledges the parent. After the parent receives that acknowledgment,
it sends `before_exit` to the child and then calls `exit(Pid, kill)`. Those two
signals to the child come from the same parent process and remain in that order.
The child returns normally if it consumes `before_exit` and terminates before
the exit signal; otherwise the monitor reports `killed`. The canonical helper
checks the `DOWN` reference and PID types.

The closed-Core diagnostic explores 21,474 terminal schedules. It reports both
`DOWN/killed` and `DOWN/normal`, with no deadlocks, blocked paths, or cutoffs.
The receive witness in either case is `ready`, `ack`, then the corresponding
`DOWN` tuple. The probe always reports `accepted: false` and does not feed into
proof admission.

With `+S 2:2`, OTP 27.3.4.1 sampled 9,998 killed and 2 normal results in 10,000
runs. OTP 29.1.2 sampled 9,978 killed and 22 normal results in 10,000 runs.
Each version produced both canonical results. Counts depend on scheduling and
are evidence from these runs, not part of the test contract. The test checks
that OTP results are among the model's two outcomes and does not require a
particular timing-dependent result to appear in a sample.

Regenerate the request from the repository root:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run --no-start \
  Shen/scripts/capture_exit_send_interleaving_probe.exs
```
