# Capture the closed Erlang Core for the relayed cross-process exit race.
# Run with LYNX_BACKEND=shen MIX_ENV=test mix run --no-start Shen/scripts/capture_exit_send_interleaving_probe.exs.
source = "Shen/tests/fixtures/exit_send_interleaving_probe.erl"
{:ok, module, beam} = :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} = :beam_lib.chunks(beam, [:debug_info])
{:ok, core} = backend.debug_info(:core_v1, module, data, [])
files = Lynx.Support.Fixtures.translate(source, module, core)
File.write!("Shen/tests/fixtures/exit_send_interleaving_request.json",
  JSON.encode!(%{"version" => "1.0", "files" => files}) <> "\n")
