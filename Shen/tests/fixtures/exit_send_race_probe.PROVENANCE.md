# Cross-process exit signal ordering probe

`exit_send_race_request.json` is the Core-to-JSON translation of
`exit_send_race_probe.erl`, captured by `capture_exit_send_race_probe.exs` with
Erlang/OTP 27.3.4.1 (ERTS 15.2.7). The source SHA-256 is
`6973ebd70c8dc3a79aa6fad77d5572080d788c9bd7da84a6ecb98461ee3e33c3`; the
request SHA-256 is
`27d42520717c9e51caf8bbe62470f529679794a69e75fe17d05e51431f92b824`.

The parent and child exchange `ready`, `go`/`go_ack`, then `hold`/`hold_ack`.
Only after receiving `hold_ack` does the parent call `exit(Pid, kill)`. The
child then waits for a final message that the parent never sends. This keeps
the child live until the cross-process exit arrives, while preserving the
same-sender order of its ordinary messages before the exit signal. The parent
returns all three consumed messages and the exact monitor `DOWN` tuple;
`canonical/0` checks the reference and PID types and reduces the tuple to the
stable outcome.

The diagnostic Core explorer reports three terminal schedules, all with the
receive sequence `ready`, `go_ack`, `hold_ack`, `DOWN/killed`. It reports no
deadlocks, blocked paths, or cutoffs. `accepted` remains false: this probe is
diagnostic and does not enter proof admission.

The canonical OTP result was `{ready,go_ack,hold_ack,{'DOWN',killed}}` on both
OTP 27.3.4.1 (ERTS 15.2.7) and OTP 29.1.2 (ERTS 17.1.1), for 1,000 runs per
release with one scheduler. Recreate the request from the repository root:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run --no-start \
  Shen/scripts/capture_exit_send_race_probe.exs
```
