# Capture the actual Erlang Core and Lynx JSON for the zero-delay timer roundtrip.
# Run with LYNX_BACKEND=shen MIX_ENV=test mix run Shen/scripts/capture_zero_timer_roundtrip.exs.
Code.require_file("../../test/support/fixtures.ex", __DIR__)
source = "Shen/tests/fixtures/zero_timer_roundtrip.erl"
{:ok, module, beam} = :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:module, ^module} = :code.load_binary(module, String.to_charlist(source), beam)

# Exercise the compiled helper on this OTP before capturing its Core.
# The worker's result and monitor message are matched by reference so unrelated
# mailbox messages cannot satisfy the harness. The timeout bounds a broken receive.
parent = self()
reference = make_ref()
{pid, monitor} =
  spawn_monitor(fn ->
    send(parent, {reference, apply(module, :run, [])})
  end)

receive do
  {^reference, true} ->
    receive do
      {:DOWN, ^monitor, :process, ^pid, :normal} -> :ok
      {:DOWN, ^monitor, :process, ^pid, reason} -> raise "OTP helper exited: #{inspect(reason)}"
    after
      5_000 -> Process.exit(pid, :kill); raise "OTP helper monitor timed out"
    end

  {^reference, result} ->
    receive do
      {:DOWN, ^monitor, :process, ^pid, _reason} -> :ok
    after
      5_000 -> Process.exit(pid, :kill)
    end
    raise "OTP helper returned unexpected result: #{inspect(result)}"

  {:DOWN, ^monitor, :process, ^pid, reason} ->
    raise "OTP helper exited before returning: #{inspect(reason)}"
after
  5_000 ->
    Process.exit(pid, :kill)
    raise "OTP helper did not complete within 5 seconds"
end

{:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} = :beam_lib.chunks(beam, [:debug_info])
{:ok, core} = backend.debug_info(:core_v1, module, data, [])
files = Lynx.Support.Fixtures.translate(source, module, core)
File.write!("Shen/tests/fixtures/zero_timer_roundtrip.json",
  JSON.encode!(%{"version" => "1.0", "files" => files}) <> "\n")
