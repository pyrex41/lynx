# Capture the real frontend output for the source in shen_state_parity_test.exs.
# Run with MIX_ENV=test mix run Shen/scripts/capture_dictionary_roundtrip.exs.
source = "Shen/tests/fixtures/shen_dictionary_roundtrip.erl"
{:ok, module, beam} = :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} = :beam_lib.chunks(beam, [:debug_info])
{:ok, core} = backend.debug_info(:core_v1, module, data, [])
files = Lynx.Support.Fixtures.translate(source, module, core)
directory = Path.join(System.tmp_dir!(), "lynx-dictionary-#{System.unique_integer([:positive])}")
try do
  [%{status: :ok}] = Lynx.Commands.verify!(Path.expand("Lean"), files, debug_dir: directory, debug: :lean)
  File.cp!(Path.join(directory, "Erlang/shen_dictionary_roundtrip.lean"), "Lean/LynxTest/Fixtures/ShenDictionaryGenerated.lean")
after
  File.rm_rf!(directory)
end
