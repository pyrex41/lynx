# Monitored demonitor flush diagnostic

`demonitor_flush_request.json` is the Core-to-JSON translation of
`demonitor_flush_probe.erl`, captured by `capture_demonitor_flush_probe.exs`
with Erlang/OTP 27.3.4.1 (ERTS 15.2.7). The source SHA-256 is
`96edbb874583136de4e0ad3cf894c8581a3c505eb8d6e34876cfe25aae8ecf30`; the
request SHA-256 is
`9b7db5ddc4701a17336d45bb8d0667e6e1df1c0975350eaab02ecd522171df0a`.

The fixture projects the monitor reference with `element(2, Pair)`. A child
waits for a relay to release it; the relay sends the release and acknowledges
the parent. The parent calls `demonitor(Reference, [flush, info])` (or
`[info]` in the negative control), then checks its mailbox with a zero-timeout
receive. This creates interleavings where the monitor is still active, its
`DOWN` is pending in the signal queue, or its `DOWN` has already reached the
mailbox. `canonical/1` validates the actual reference and PID in any returned
`DOWN` tuple.

OTP 27's `erts_internal:flush_monitor_messages/3` helper selectively receives
one five-element tuple whose second field is the reference, then returns after
zero milliseconds; this is the flush behavior modeled here. With flush enabled,
the diagnostic explores `{true, timeout}` and `{false, timeout}`. Without
flush, it additionally returns `{false, {'DOWN', normal}}`, showing the stale
message that the option removes. Each closed Core run has 31,250 terminal
schedules and no deadlocks, blocked paths, or cutoffs. The probe remains
diagnostic (`accepted: false`) and does not enter proof admission.

On 10,000 runs with `+S 2:2`, OTP 27.3.4.1 produced 9,991
`{false, timeout}` and 9 `{true, timeout}` results with flush; without flush it
produced 9,983 `{false, {'DOWN', normal}}` and 17 `{true, timeout}` results.
OTP 29.1.2 produced the same two result sets: flush counts 9,991/9 and no-flush
counts 9,995/5. These counts depend on scheduling. Tests allow any nonempty
sampled subset of the model outcomes while checking that the negative control
does observe a queued `DOWN`.

Regenerate the request from the repository root:

```sh
LYNX_BACKEND=shen MIX_ENV=test mix run --no-start \
  Shen/scripts/capture_demonitor_flush_probe.exs
```
