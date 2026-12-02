# Regenerate the diagnostic Core and Lean artifacts from the real Erlang fixture.
# Run with MIX_ENV=test mix run Shen/scripts/capture_self_roundtrip.exs.
source = "Shen/tests/fixtures/self_roundtrip.erl"
{:ok, module, beam} = :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} = :beam_lib.chunks(beam, [:debug_info])
{:ok, core} = backend.debug_info(:core_v1, module, data, [])
files = Lynx.Support.Fixtures.translate(source, module, core)
File.write!("Shen/tests/fixtures/self_roundtrip.json", JSON.encode!(%{"version" => "1.0", "files" => files}) <> "\n")

directory = Path.join(System.tmp_dir!(), "lynx-self-roundtrip-#{System.unique_integer([:positive])}")
try do
  [%{status: :ok}] = Lynx.Commands.verify!(Path.expand("Lean"), files, debug_dir: directory, debug: :lean)
  File.cp!(Path.join(directory, "Erlang/lynx_self_roundtrip.lean"), "Lean/LynxTest/Fixtures/SelfRoundtrip.lean")
after
  File.rm_rf!(directory)
end
