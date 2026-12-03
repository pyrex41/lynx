# Capture the real Erlang Core and emitted Shen law request for child-to-parent send.
# Run with LYNX_BACKEND=shen MIX_ENV=test mix run --no-start Shen/scripts/capture_spawn_send_probe.exs.
source = "Shen/tests/fixtures/spawn_send_probe.erl"
{:ok, _module, beam} =
  :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])
{:module, :spawn_send_probe} =
  :code.load_binary(:spawn_send_probe, String.to_charlist(source), beam)
otp_result = :spawn_send_probe.run()
true = otp_result
IO.puts("OTP comparison: PASS (run/0 returned #{inspect(otp_result)})")

debug_dir =
  Path.join(System.tmp_dir!(), "lynx-capture-spawn-send-#{System.unique_integer([:positive])}")

try do
  law = %{name: {:spawn_send, []}, ensures: :run, proof: "(spawn-send-all-runs)"}
  reports = Lynx.verify(beam, [law], backend: :shen, cache: false, debug_dir: debug_dir)

  Enum.each(reports, fn report ->
    IO.puts(
      "Shen law frontend: #{report.status} (#{report.module})" <>
        if(report.diagnostics == [], do: "", else: " — #{Enum.map_join(report.diagnostics, "; ", & &1.message)}")
    )
  end)

  request = debug_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()
  request = Map.delete(request, "debug_dir")

  request =
    update_in(request["files"], fn files ->
      Enum.map(files, fn file ->
        if String.ends_with?(file["file"], source) do
          %{file | "file" => source}
        else
          file
        end
      end)
    end)

  File.write!(
    "Shen/tests/fixtures/spawn_send_request.json",
    JSON.encode!(request) <> "\n"
  )
after
  File.rm_rf!(debug_dir)
end
