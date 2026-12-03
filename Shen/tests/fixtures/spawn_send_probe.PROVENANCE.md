# Child-to-parent send law request

`spawn_send_request.json` is the emitted Lynx law request for the closed Erlang
program in `spawn_send_probe.erl`, captured by
`capture_spawn_send_probe.exs` with `Lynx.verify/3` and the Shen backend. The
law is `spawn_send/0`, with `run/0` as its concurrent `ensures` function.

The translated `run/0` and generated `-run/0-fun-0-/1` closure are both
classified `concurrent`. The closure has one lexical parameter, `Parent`. The
program dispatcher entry passes `cap1` as that closure argument and captures
the same `cap1` value; this preserves the parent's PID across the spawn. These
are the exact generated module/function/purity/capture entries in the request,
not hand-authored dispatcher data.

The behavior was compared against OTP by invoking `run/0`: it returns `true`.
Capture prints this OTP result separately from the Shen law frontend report.
The request carries the `(spawn-send-all-runs)` certificate for the original
`ensures` helper. The native and host verifiers use the same dispatcher and
body checks. The capture removes its temporary debug directory from the
request and stores repository-relative source paths.

Regenerate from the repository root with the pinned OTP/Elixir environment:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run --no-start \
  Shen/scripts/capture_spawn_send_probe.exs
```
