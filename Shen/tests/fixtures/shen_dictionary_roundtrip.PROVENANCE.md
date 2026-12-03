`shen_dictionary_roundtrip.erl` reproduces the four function bodies in
`test/lynx/shen_state_parity_test.exs` under a stable module name.
`Lean/LynxTest/Fixtures/ShenDictionaryGenerated.lean` is the actual frontend
output captured by `MIX_ENV=test mix run Shen/scripts/capture_dictionary_roundtrip.exs`.
The capture uses the Erlang compiler's Core output, Lynx's translation, and the
Lean runner. The audit constructs its own minimal dispatch table for the
generated functions; it does not claim that table is itself generated.
