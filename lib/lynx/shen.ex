defmodule Lynx.Shen do
  @moduledoc """
  Runs the experimental Shen backend on Lynx's assembled translation data.

  The frontend and law predicate functions are shared with the Lean backend.
  The verifier supports pure and sequential expectations and closed single-root
  reachability without starting Lean. It reads certificates as inert data.
  """

  @protocol_version "1.0"
  @statuses %{"ok" => :ok, "error" => :error, "skipped" => :skipped}
  @severities %{"error" => :error, "warning" => :warning, "information" => :information}
  @default_timeout 120_000

  @doc false
  def validate_options!(opts) do
    allowed = [:cutoffs, :dynamic, :termination_suffixes, :options, :cache, :debug_dir, :timeout]

    for {key, _} <- opts, key not in allowed do
      raise ArgumentError, "unsupported Shen backend option: #{inspect(key)}"
    end

    unless Keyword.get(opts, :termination_suffixes, %{}) == %{} do
      raise ArgumentError, "the Shen backend does not accept Lean termination suffixes"
    end

    unless Keyword.get(opts, :options, []) == [] do
      raise ArgumentError, "the Shen backend does not accept Lean elaborator options"
    end

    unless Keyword.get(opts, :cache, false) == false do
      raise ArgumentError, "the Shen backend currently verifies from scratch; use cache: false"
    end

    timeout = Keyword.get(opts, :timeout, @default_timeout)

    unless is_integer(timeout) and timeout > 0 do
      raise ArgumentError, "Shen backend timeout must be a positive number of milliseconds"
    end

    case Keyword.fetch(opts, :debug_dir) do
      :error -> :ok
      {:ok, directory} when is_binary(directory) -> :ok
      {:ok, other} -> raise ArgumentError, "debug_dir must be a path, got: #{inspect(other)}"
    end

    :ok
  end

  @doc false
  @spec verify!(String.t(), [map()], keyword()) :: [Lynx.report()]
  def verify!(project_dir, files, opts \\ []) when is_list(files) and is_list(opts) do
    validate_options!(opts)

    request = %{
      "command" => "verify",
      "version" => @protocol_version,
      "options" => %{},
      "files" => inline_literals(files)
    }

    request =
      case Keyword.fetch(opts, :debug_dir) do
        {:ok, directory} ->
          request
          |> Map.put("debug_dir", Path.expand(directory))
          |> Map.put("toolchain", toolchain())

        :error ->
          request
      end

    reports =
      project_dir
      |> runner!(request, Keyword.get(opts, :timeout, @default_timeout))
      |> Enum.map(&decode_verify!/1)

    unless Enum.map(reports, & &1.module) == Enum.map(files, &Map.fetch!(&1, "module")) do
      raise "Shen runner did not report every translated module exactly once in dependency order"
    end

    if Enum.any?(reports, &(&1.status != :ok)) &&
         not Enum.any?(reports, fn report ->
           Enum.any?(report.diagnostics, &(&1.severity == :error))
         end) do
      raise "Shen runner reported a failed verification without an error diagnostic"
    end

    reports
  end

  @doc false
  def toolchain do
    release = System.otp_release()
    path = Path.join([to_string(:code.root_dir()), "releases", release, "OTP_VERSION"])

    otp =
      case File.read(path) do
        {:ok, version} -> String.trim(version)
        {:error, _} -> release
      end

    %{otp: otp, elixir: System.version()}
  end

  # The translator keeps the complete literal inline. Pool names are for the
  # Lean renderer, which emits separate definitions for large constants.
  defp inline_literals(%{"kind" => kind} = node) when kind in ~w(cons tuple map bitstring) do
    node |> Map.delete("pooled") |> inline_literal_fields()
  end

  defp inline_literals(node) when is_map(node), do: inline_literal_fields(node)
  defp inline_literals(nodes) when is_list(nodes), do: Enum.map(nodes, &inline_literals/1)
  defp inline_literals(value), do: value

  defp inline_literal_fields(node) do
    Map.new(node, fn {key, value} -> {key, inline_literals(value)} end)
  end

  @doc false
  def runner!(project_dir, request, timeout \\ @default_timeout) do
    executable = System.get_env("LYNX_SHEN_PYTHON", "python3")

    python =
      System.find_executable(executable) ||
        raise "Python executable #{inspect(executable)} not found for the Shen backend"

    runner = Path.join(project_dir, "scripts/runner.py")

    unless File.regular?(runner) do
      raise "Shen runner not found at #{runner}"
    end

    port =
      Port.open({:spawn_executable, String.to_charlist(python)}, [
        :binary,
        :exit_status,
        :use_stdio,
        :hide,
        {:line, 1_000_000},
        {:args, [runner, "--stdio"]},
        {:cd, project_dir}
      ])

    ref = Port.monitor(port)
    deadline = System.monotonic_time(:millisecond) + timeout

    try do
      Port.command(port, JSON.encode!(request) <> "\n")
      collect_responses(port, ref, [], deadline)
    after
      if Port.demonitor(ref, [:flush, :info]), do: Port.close(port)
    end
  end

  defp collect_responses(port, ref, responses, deadline) do
    output = collect_response(port, ref, [], deadline)

    response =
      case JSON.decode(output) do
        {:ok, response} -> response
        {:error, reason} -> raise "Shen runner returned invalid JSON: #{inspect(reason)}"
      end

    case response do
      %{"status" => "failure", "message" => message} when is_binary(message) ->
        raise message

      %{"status" => "done"} ->
        Enum.reverse(responses)

      %{"status" => status} when status in ["ok", "error", "skipped"] ->
        collect_responses(port, ref, [response | responses], deadline)

      _ ->
        raise "Shen runner returned an unexpected response: #{inspect(response)}"
    end
  end

  defp collect_response(port, ref, chunks, deadline) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^port, {:data, {:eol, data}}} ->
        [data | chunks] |> Enum.reverse() |> IO.iodata_to_binary()

      {^port, {:data, {:noeol, data}}} ->
        collect_response(port, ref, [data | chunks], deadline)

      {^port, {:exit_status, status}} ->
        raise "Shen runner exited with status #{status} before completing its response"

      {:DOWN, ^ref, :port, ^port, reason} ->
        raise "Shen runner stopped before completing its response: #{inspect(reason)}"
    after
      remaining -> raise "Shen runner timed out before completing its response"
    end
  end

  defp decode_verify!(%{
         "status" => status,
         "file" => file,
         "module" => module,
         "time_ms" => time,
         "cached" => false,
         "theorems" => theorems,
         "diagnostics" => diagnostics
       })
       when status in ["ok", "error", "skipped"] and is_binary(file) and is_binary(module) and
              is_integer(time) and time >= 0 and is_list(theorems) and is_list(diagnostics) do
    %{
      status: Map.fetch!(@statuses, status),
      file: file,
      module: module,
      time_ms: time,
      cached: false,
      theorems: Enum.map(theorems, &decode_theorem!/1),
      diagnostics: Enum.map(diagnostics, &decode_diagnostic!/1)
    }
  end

  defp decode_verify!(response),
    do: raise("Shen runner returned an invalid verification report: #{inspect(response)}")

  defp decode_theorem!(%{"name" => name, "time_ms" => time})
       when is_binary(name) and is_integer(time) and time >= 0,
       do: %{name: name, time_ms: time}

  defp decode_theorem!(theorem),
    do: raise("Shen runner returned an invalid theorem timing: #{inspect(theorem)}")

  defp decode_diagnostic!(
         %{
           "file" => file,
           "module" => module,
           "declaration" => declaration,
           "severity" => severity,
           "message" => message
         } = diagnostic
       )
       when is_binary(file) and is_binary(module) and
              (is_binary(declaration) or is_nil(declaration)) and
              severity in ["error", "warning", "information"] and is_binary(message) do
    decoded = %{
      file: file,
      module: module,
      declaration: declaration,
      severity: Map.fetch!(@severities, severity),
      message: message
    }

    Enum.reduce([{"line", :line}, {"column", :column}], decoded, fn {key, atom}, decoded ->
      case Map.fetch(diagnostic, key) do
        :error -> decoded
        {:ok, value} when is_integer(value) and value > 0 -> Map.put(decoded, atom, value)
        _ -> raise "Shen runner returned an invalid diagnostic: #{inspect(diagnostic)}"
      end
    end)
  end

  defp decode_diagnostic!(diagnostic),
    do: raise("Shen runner returned an invalid diagnostic: #{inspect(diagnostic)}")
end
