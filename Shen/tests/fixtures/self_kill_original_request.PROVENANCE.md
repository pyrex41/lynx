# Original self-kill law request

`self_kill_original_request.json` is the JSON request emitted by
`Lynx.Shen` while evaluating the original `examples/concurrency/self_kill.exs`.
Reproduce it with
`Shen/scripts/capture_self_kill_original.exs` and the pinned Shen wrapper.

The capture adapts only the `use Lynx.Case` backend option and substitutes
`(capture-only)` for the Lean proof heredocs; the Erlang/Elixir helpers, law
expressions, generated functions, and dispatcher are from the original source.
Thus the request records the frontend output, not a successful Shen proof.
Currently Shen reports `expected a single spawn theorem and its dispatcher
table` for this original module. Production code is intentionally unchanged.

The script also runs the original helper functions in OTP workers monitored to
completion. It confirms `self_kill() == :ok`; repeated `self_signal()` calls
are reported as observations only and do not establish either existential law.
In the 1,000-run capture, only `:survived` was observed, so OTP did not
empirically witness `self_signal_may_exit` in that sample.
