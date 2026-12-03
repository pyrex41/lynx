# Capture the original self_kill_is_final law alone. The function definitions
# and the law's name and expects expression are copied verbatim from the
# example. Only the backend and proof transport are changed.
source = "examples/concurrency/self_kill.exs"
original = File.read!(source)
[first, _other_laws] = String.split(original, "    law self_signal_is_either,", parts: 2)

selected =
  first
  |> String.replace("use Lynx.Case", "use Lynx.Case, backend: :shen")
  |> then(&Regex.replace(~r/proof:\s*~LEAN\"\"\".*?\"\"\"/s, &1,
    "proof: \"(self-kill-all-runs 2 64)\""))
  |> Kernel.<>("  end\nend\n")

unless String.contains?(selected, "expects: self_kill() == :ok") and
         String.contains?(selected, "proof: \"(self-kill-all-runs 2 64)\"") do
  raise "the original self-kill law or its explicit proof payload was not selected"
end

ExUnit.start(autorun: false)
Code.eval_string(selected, [], file: source)
ExUnit.run()

request_path = "tmp/SelfKillProofsTest/laws-self-kill/request.json"
request = request_path |> File.read!() |> JSON.decode!()
request =
  request
  |> Map.delete("debug_dir")
  |> update_in(["files"], fn files ->
    Enum.map(files, fn file ->
      canonical =
        if String.ends_with?(file["file"], "/" <> source), do: source, else: file["file"]
      %{file | "file" => canonical}
    end)
  end)

output = System.fetch_env!("SELF_KILL_SINGLE_CAPTURE")
File.write!(output, JSON.encode!(request) <> "\n")
IO.puts("Fresh single-law capture: #{output}")
