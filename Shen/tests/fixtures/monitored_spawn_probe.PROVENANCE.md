# Monitored-spawn Core probe

`monitored_spawn_request.json` is the Core-to-JSON translation of the real
Erlang source `monitored_spawn_probe.erl`, captured with Erlang/OTP 27.3.4.1
(ERTS 15.2.7) using `capture_monitored_spawn_probe.exs`. Its SHA-256 is
`4b7b9c95bd63ac6b086115c35b110a7500066de2d00f17fa5af430547337eb9b`; the
source SHA-256 is
`8f641801f7b9ce3a25e49c6ef073d879df101fb0169a9946f58704745b790407`.

The closed `run/0` source starts a monitored child that sends `before_msg`
and `after_msg`, then exits normally. The parent consumes three catch-all
messages and returns all three consumed values. Since the child emits only two ordinary
messages, the third value is its monitor DOWN. The `canonical/0` helper calls
`run/0` and returns the two messages and DOWN reason while pattern matching the
real DOWN reference, type, and PID fields. The source probe compiles the actual
`run/0` Core function directly into `cc` instructions and reports both the root
receive events from every terminal trace and the canonicalized return values.
`test_concurrent_probe.py` requires every terminal trace and return value to
show exactly `before_msg`, `after_msg`, then DOWN/normal, and compares that
canonical result with OTP.

The probe was checked with OTP 27.3.4.1 in the pinned case-pack container and
OTP 29.1.2 (ERTS 17.1.1) in the live aarch64 container; both return
`{before_msg,after_msg,{'DOWN',normal}}`. This is an exploratory diagnostic only: the CLI always reports
`accepted: false` and does not enter proof admission.

Regenerate the Core request from the repository root with the pinned Elixir/OTP
toolchain:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run --no-start \
  Shen/scripts/capture_monitored_spawn_probe.exs
```
