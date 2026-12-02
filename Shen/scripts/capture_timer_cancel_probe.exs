# Capture the actual Erlang Core for the zero-delay timer/cancel race probe.
# Run with LYNX_BACKEND=shen MIX_ENV=test mix run --no-start Shen/scripts/capture_timer_cancel_probe.exs.
source = "Shen/tests/fixtures/timer_cancel_probe.erl"
{:ok, module, beam} = :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} = :beam_lib.chunks(beam, [:debug_info])
{:ok, core} = backend.debug_info(:core_v1, module, data, [])
files = Lynx.Support.Fixtures.translate(source, module, core)
File.write!("Shen/tests/fixtures/timer_cancel_request.json",
  JSON.encode!(%{"version" => "1.0", "files" => files}) <> "\n")
