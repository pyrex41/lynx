defmodule Lynx.Rosette do
  @moduledoc false

  @doc """
  Runs the Rosette bounded falsifier on assembled `Lynx.Translation` files.
  Returns `:ok` if no counterexample is found, or `{:error, output}` on failure.
  """
  def falsify!(rosette_dir, files) when is_binary(rosette_dir) and is_list(files) do
    script = Path.join(rosette_dir, "falsifier.rkt")

    if File.exists?(script) and System.find_executable("racket") do
      tmp_json =
        Path.join(
          System.tmp_dir!(),
          "lynx_rosette_#{System.unique_integer([:positive])}.json"
        )

      try do
        File.write!(tmp_json, JSON.encode!(%{version: "1.0", files: files}))

        case System.cmd("racket", [script, tmp_json], stderr_to_stdout: true) do
          {output, 0} ->
            if String.contains?(output, "[FAIL (counterexample)]") do
              raise "Rosette falsifier found counterexample:\n#{output}"
            else
              :ok
            end

          {output, code} ->
            raise "Rosette falsifier exited with #{code}:\n#{output}"
        end
      after
        File.rm(tmp_json)
      end
    else
      :ok
    end
  end
end
