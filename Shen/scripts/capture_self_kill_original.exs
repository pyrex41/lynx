# Capture the original self_kill.exs law translation without changing its
# program or predicates. Only select Shen and replace Lean-only proof payloads.
# Run from the root with the pinned tools on PATH:
#   LYNX_BACKEND=shen MIX_ENV=test mix run Shen/scripts/capture_self_kill_original.exs

source = "examples/concurrency/self_kill.exs"
original = File.read!(source)

shen_source =
  original
  |> String.replace("use Lynx.Case", "use Lynx.Case, backend: :shen")
  |> then(&Regex.replace(~r/proof:\s*~LEAN\"\"\".*?\"\"\"/s, &1, "proof: \"(capture-only)\""))

unless shen_source != original and
         Enum.all?(
           ["self_kill_is_final", "self_signal_may_survive", "self_signal_may_exit"],
           &String.contains?(shen_source, &1)
         ) do
  raise "failed to adapt the original self_kill.exs laws for capture"
end

ExUnit.start()
Code.eval_string(shen_source, [], file: source)

# Compare the original functions on OTP in monitored workers. The result is
# sent before each worker exits; collecting both the message and DOWN avoids
# treating a transient send as proof that the whole invocation completed.
defmodule SelfKillCapture do
  def monitored(fun) do
    parent = self()
    token = make_ref()
    {pid, ref} = spawn_monitor(fn -> send(parent, {token, fun.()}) end)

    receive do
      {^token, result} ->
        receive do
          {:DOWN, ^ref, :process, ^pid, :normal} -> result
          {:DOWN, ^ref, :process, ^pid, reason} -> raise "OTP helper exited: #{inspect(reason)}"
        after
          5_000 -> raise "OTP helper did not exit"
        end

      {:DOWN, ^ref, :process, ^pid, reason} ->
        raise "OTP helper exited without returning: #{inspect(reason)}"
    after
      5_000 ->
        Process.exit(pid, :kill)
        raise "OTP helper did not return"
    end
  end
end

otp_kill = SelfKillCapture.monitored(&SelfKillProofsTest.self_kill/0)
true = otp_kill == :ok
signal_runs = String.to_integer(System.get_env("SELF_SIGNAL_RUNS", "1000"))

otp_signals =
  for _ <- 1..signal_runs, do: SelfKillCapture.monitored(&SelfKillProofsTest.self_signal/0)

true = Enum.all?(otp_signals, &(&1 in [:survived, :exited]))
IO.puts("OTP monitored comparison: self_kill_is_final => :ok")

IO.puts(
  "OTP monitored self_signal outcomes in #{signal_runs} runs: #{inspect(Enum.uniq(otp_signals))}"
)

# Run the original laws. Unsupported laws are expected to fail verification at
# present, but Lynx.Shen writes the exact request before invoking its checker.
ExUnit.run()

request_path = "tmp/SelfKillProofsTest/laws-self-kill/request.json"
request = request_path |> File.read!() |> JSON.decode!()

# The emitted request has a per-run diagnostic directory; omit it from the
# stable fixture and keep source paths repository-relative.
request =
  request
  |> Map.delete("debug_dir")
  |> update_in(["files"], fn files ->
    Enum.map(files, fn file ->
      file_path = file["file"]

      canonical =
        if String.ends_with?(file_path, "/" <> source),
          do: source,
          else: file_path

      %{file | "file" => canonical}
    end)
  end)

File.write!(
  "Shen/tests/fixtures/self_kill_original_request.json",
  JSON.encode!(request) <> "\n"
)

IO.puts(
  "Captured original self_kill.exs request: Shen/tests/fixtures/self_kill_original_request.json"
)
