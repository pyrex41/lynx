# Abnormal monitored-child Core probe

`monitored_kill_request.json` is captured from the real
`monitored_kill_probe.erl` source using Erlang/OTP 27.3.4.1 (ERTS 15.2.7).
The request SHA-256 is
`bb52a6aec3fba6fb955ca7464a7e7ce1b9119a0d21eb141938e305dff1f3bb7b`; the
source SHA-256 is
`bf9506d66b4ff5162f49ea25062568a36f08115ae3e41ffc894f3b03f45f2d03`.
Regenerate with `LYNX_BACKEND=shen MIX_ENV=test mix run --no-start
Shen/scripts/capture_monitored_kill_probe.exs`.

`run/0` starts a monitored child that calls `erlang:exit(self(), kill)` and
then attempts to send `survived`. The parent returns its first received
message. `canonical/0` accepts only a DOWN tuple with a reference, `process`
type, PID, and `killed` reason, then removes the runtime-specific reference and
PID from the returned term. The diagnostic compiler lowers the actual Core
`exit/2` call to the existing self-exit instruction. The test checks all
terminal scheduler traces; they show the kill exit before monitor DOWN delivery,
then the parent's receive, and never include the child’s post-exit send.

The OTP comparison returned `{'DOWN',killed}` on OTP 27.3.4.1 and OTP 29.1.2
(ERTS 17.1.1), matching the model’s receive trace and canonical outcome. The
probe remains diagnostic only: it reports `accepted: false` and has no proof
admission path.
