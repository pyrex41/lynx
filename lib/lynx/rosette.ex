defmodule Lynx.Rosette do
  @moduledoc false

  # An optional check for development: before Lean verifies a group of laws,
  # `rosette/falsifier.rkt` searches for inputs that make them false. It needs
  # Racket and Rosette, which nothing else in Lynx does, so it only runs when
  # `LYNX_ROSETTE` asks for it. See "Finding counterexamples" in `Lynx.Case`.

  @script Path.expand("../../rosette/falsifier.rkt", __DIR__)

  @doc """
  Whether `LYNX_ROSETTE` asks for the falsifier.
  """
  def enabled?, do: System.get_env("LYNX_ROSETTE", "") not in ["", "0"]

  @doc """
  Whether `LYNX_ROSETTE=verbose` asks for a line per law.
  """
  def verbose?, do: System.get_env("LYNX_ROSETTE") == "verbose"

  @doc """
  Runs the falsifier on assembled `Lynx.Translation` files.

  Returns one `{status, description}` per law, where the status is `:pass`,
  `:partial`, `:skip` or `:fail`. Raises when Racket or Rosette is missing, or
  the falsifier does not finish.

  ## Options

    * `:script` - the path of the falsifier
    * `:timeout` - the seconds the falsifier may take, 60 by default

  """
  def check(files, opts \\ []) when is_list(files) and is_list(opts) do
    script = Keyword.get(opts, :script, @script)
    timeout = Keyword.get(opts, :timeout, 60)

    if not File.exists?(script) do
      raise "LYNX_ROSETTE is set, but the falsifier was not found at #{script}"
    end

    if System.find_executable("racket") == nil do
      raise "LYNX_ROSETTE is set, but `racket` is not on the PATH. " <>
              "Install Racket, then Rosette with `raco pkg install rosette`"
    end

    json =
      Path.join(
        System.tmp_dir!(),
        "lynx_rosette_#{System.pid()}_#{System.unique_integer([:positive])}.json"
      )

    try do
      File.write!(json, JSON.encode!(%{version: "1.0", files: files}))

      args = [script, json, Integer.to_string(timeout)]

      case System.cmd("racket", args, stderr_to_stdout: true) do
        {output, 0} ->
          for line <- String.split(output, "\n"),
              [_, status, description] <- [Regex.run(~r/^\[([^\]]+)\] (.*)$/, line)],
              status = status(status) do
            {status, description}
          end

        {output, 3} ->
          raise "The Rosette falsifier did not finish within its time limit:\n#{output}"

        {output, code} ->
          hint =
            if output =~ "collection not found",
              do: "\nIs Rosette installed? Try `raco pkg install rosette`",
              else: ""

          raise "The Rosette falsifier exited with status #{code}:\n#{output}#{hint}"
      end
    after
      File.rm(json)
    end
  end

  @doc """
  Runs the falsifier as `check/2` does and raises on a counterexample.

  Otherwise prints what it checked, a line per law when `LYNX_ROSETTE=verbose`
  and a summary when not, and returns the report.
  """
  def falsify!(files, opts \\ []) do
    report = check(files, opts)

    case for {:fail, description} <- report, do: description do
      [] ->
        if report != [], do: IO.puts(summary(report))
        report

      failures ->
        lines = Enum.map_join(failures, "\n", &("  " <> &1))
        raise "Rosette found a counterexample:\n#{lines}"
    end
  end

  defp status("PASS (bounded)"), do: :pass
  defp status("PARTIAL"), do: :partial
  defp status("SKIP"), do: :skip
  defp status("FAIL (counterexample)"), do: :fail
  defp status(_), do: nil

  defp summary(report) do
    if verbose?() do
      Enum.map_join(report, "\n", fn {status, description} ->
        "Rosette #{label(status)}: #{description}"
      end)
    else
      counts = Enum.frequencies_by(report, &elem(&1, 0))

      parts =
        for status <- [:pass, :partial, :skip], count = counts[status] do
          "#{count} #{label(status)}"
        end

      "Rosette: #{Enum.join(parts, ", ")} (LYNX_ROSETTE=verbose lists the laws)"
    end
  end

  defp label(:pass), do: "found no counterexample within its bounds"
  defp label(:partial), do: "partly checked"
  defp label(:skip), do: "skipped"
end
