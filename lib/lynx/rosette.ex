defmodule Lynx.Rosette do
  @moduledoc false

  # An optional check for development: before Lean verifies a group of laws,
  # `rosette/falsifier.rkt` searches for inputs that make them false. It needs
  # Racket and Rosette, which nothing else in Lynx does, so it only runs when
  # `LYNX_ROSETTE` asks for it. See `guides/rosette.md`.

  @script Path.expand("../../rosette/falsifier.rkt", __DIR__)

  @boundary_values [0, -1, 1, 2, -2, [], [0], <<>>, <<0>>, true, false, %{}]

  @doc """
  Returns the Rosette mode requested by `LYNX_ROSETTE`:

    * `:off` — disabled (unset, `""`, or `"0"`)
    * `:only` — run Rosette falsification only, skipping Lean (`"only"` or `"only:verbose"`)
    * `:precheck` — run Rosette before Lean (any other value, e.g. `"1"` or `"verbose"`)
  """
  def mode do
    case System.get_env("LYNX_ROSETTE", "") do
      value when value in ["", "0"] -> :off
      value when value in ["only", "only:verbose"] -> :only
      _ -> :precheck
    end
  end

  @doc """
  Whether `LYNX_ROSETTE` asks for the falsifier.
  """
  def enabled?, do: mode() != :off

  @doc """
  Whether `LYNX_ROSETTE` asks for a line per law (`"verbose"` or `"only:verbose"`).
  """
  def verbose?, do: System.get_env("LYNX_ROSETTE") in ["verbose", "only:verbose"]

  @doc """
  Runs the falsifier on assembled `Lynx.Translation` files.

  Returns one `{status, description}` per law, where the status is `:proved`,
  `:pass`, `:partial`, `:vacuous`, `:skip`, or `:fail`. Raises when Racket or
  Rosette is missing, or the falsifier does not finish.

  ## Options

    * `:script` - the path of the falsifier
    * `:module` - compiled Elixir module (enables concrete-first BEAM pre-pass and counterexample confirmation)
    * `:timeout` - the seconds the falsifier may take (default `LYNX_ROSETTE_TIMEOUT` or `30`)
    * `:solver_timeout` - per-query Z3 timeout in ms (default `LYNX_ROSETTE_SOLVER_TIMEOUT` or `2000`)
    * `:max_combos` - maximum input shape combinations per law (default `LYNX_ROSETTE_COMBOS`)
    * `:max_steps` - maximum total calls per law (default `LYNX_ROSETTE_STEPS`)
    * `:max_path_calls` - maximum calls along a single path (default `LYNX_ROSETTE_CALLS`)
    * `:server` - whether to use the persistent Racket worker (default `true` when using the default script)

  """
  def check(files, opts \\ []) when is_list(files) and is_list(opts) do
    module = Keyword.get(opts, :module)

    case concrete_precheck(module, files) do
      {:fail, failures} ->
        Enum.map(failures, &{:fail, &1})

      :ok ->
        run_rosette(files, opts, module)
    end
  end

  defp run_rosette(files, opts, module) do
    script = Keyword.get(opts, :script, @script)
    timeout = opt_int(opts, :timeout, "LYNX_ROSETTE_TIMEOUT", 30)
    solver_timeout = opt_int(opts, :solver_timeout, "LYNX_ROSETTE_SOLVER_TIMEOUT", nil)
    max_combos = opt_int(opts, :max_combos, "LYNX_ROSETTE_COMBOS", nil)
    max_steps = opt_int(opts, :max_steps, "LYNX_ROSETTE_STEPS", nil)
    max_path_calls = opt_int(opts, :max_path_calls, "LYNX_ROSETTE_CALLS", nil)

    use_server? =
      Keyword.get(opts, :server, script == @script and System.get_env("LYNX_ROSETTE_SERVER") != "0")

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

      output =
        if use_server? do
          request =
            %{json: json, timeout: timeout}
            |> maybe_put(:solver_timeout, solver_timeout)
            |> maybe_put(:max_combos, max_combos)
            |> maybe_put(:max_steps, max_steps)
            |> maybe_put(:max_path_calls, max_path_calls)

          case Lynx.Rosette.Server.run(script, request, (timeout + 15) * 1000) do
            {:ok, out} ->
              out

            {:error, :timeout} ->
              raise "The Rosette falsifier did not finish within its time limit"

            {:error, {:exit_status, code, out}} ->
              raise_rosette_error!(code, out)

            {:error, reason} ->
              raise "The Rosette server failed: #{inspect(reason)}"
          end
        else
          args =
            [script, json, Integer.to_string(timeout)] ++
              flag("--solver-timeout", solver_timeout) ++
              flag("--max-combos", max_combos) ++
              flag("--max-steps", max_steps) ++
              flag("--max-path-calls", max_path_calls)

          case System.cmd("racket", args, stderr_to_stdout: true) do
            {out, 0} ->
              out

            {out, 3} ->
              raise "The Rosette falsifier did not finish within its time limit:\n#{out}"

            {out, code} ->
              raise_rosette_error!(code, out)
          end
        end

      output
      |> parse_report()
      |> Enum.map(&confirm_on_beam(&1, module))
    after
      File.rm(json)
    end
  end

  defp raise_rosette_error!(code, output) do
    hint =
      if output =~ "collection not found",
        do: "\nIs Rosette installed? Try `raco pkg install rosette`",
        else: ""

    raise "The Rosette falsifier exited with status #{code}:\n#{output}#{hint}"
  end

  defp parse_report(output) do
    for line <- String.split(output, "\n"),
        [_, status_str, description] <- [Regex.run(~r/^\[([^\]]+)\] (.*)$/, line)],
        status = status(status_str) do
      {status, description}
    end
  end

  @doc """
  Runs the falsifier as `check/2` does and raises on a counterexample.

  Otherwise prints what it checked, a line per law when `LYNX_ROSETTE=verbose`
  or `LYNX_ROSETTE=only:verbose` and a summary when not, and returns the report.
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

  # Concrete-first BEAM boundary pre-pass: catches obvious bugs in milliseconds
  # before invoking Racket/Z3 when a compiled module with exported laws is given.
  defp concrete_precheck(nil, _files), do: :ok

  defp concrete_precheck(module, files) when is_atom(module) do
    if Code.ensure_loaded?(module) do
      theorems =
        for file <- files,
            %{"kind" => "theorem", "name" => name, "params" => params} = thm <- file["contents"],
            is_map(thm["ensures"]),
            length(params) <= 2 do
          {file["module"], name, params}
        end

      failures =
        Enum.flat_map(theorems, fn {law_mod, name, params} ->
          fun = String.to_atom(name)
          arity = length(params)

          if function_exported?(module, fun, arity) do
            case find_beam_failure(module, fun, arity) do
              {:fail, args, message} ->
                args_str =
                  params
                  |> Enum.zip(args)
                  |> Enum.map_join(", ", fn {p, v} -> "#{p} = #{inspect(v)}" end)

                call_str = "#{inspect(module)}.#{name}(#{Enum.map_join(args, ", ", &inspect/1)})"

                prefix =
                  if args == [],
                    do: "#{law_mod}.#{name}: #{message}",
                    else: "#{law_mod}.#{name}: #{args_str} -- #{message}"

                ["#{prefix} (confirmed on BEAM; repro: `#{call_str}`)"]

              :ok ->
                []
            end
          else
            []
          end
        end)

      if failures == [], do: :ok, else: {:fail, failures}
    else
      :ok
    end
  end

  defp find_beam_failure(module, fun, 0) do
    run_beam_call(module, fun, [])
  end

  defp find_beam_failure(module, fun, 1) do
    Enum.find_value(@boundary_values, :ok, fn a ->
      case run_beam_call(module, fun, [a]) do
        :ok -> nil
        fail -> fail
      end
    end)
  end

  defp find_beam_failure(module, fun, 2) do
    small = [0, -1, 1, 2, [], <<>>, true, false]

    Enum.find_value(small, :ok, fn a ->
      Enum.find_value(small, fn b ->
        case run_beam_call(module, fun, [a, b]) do
          :ok -> nil
          fail -> fail
        end
      end)
    end)
  end

  defp run_beam_call(module, fun, args) do
    try do
      case apply(module, fun, args) do
        true -> :ok
        other -> {:fail, args, "ensures returned #{inspect(other)}"}
      end
    rescue
      # ArgumentError from `requires` means this input didn't satisfy requires.
      ArgumentError -> :ok
      e in RuntimeError -> {:fail, args, Exception.message(e)}
      _ -> :ok
    catch
      _, _ -> :ok
    end
  end

  # When Rosette finds a counterexample, verify it on the BEAM if possible and
  # attach a copy-pasteable reproduction call.
  defp confirm_on_beam({:fail, description} = entry, module) when is_atom(module) and not is_nil(module) do
    with true <- Code.ensure_loaded?(module),
         [_, name, args_str] <- Regex.run(~r/^[^\s]+\.([^\s:]+): (.*?) -- /, description),
         {:ok, values} <- parse_counterexample_args(args_str),
         fun = String.to_atom(name),
         true <- function_exported?(module, fun, length(values)) do
      call_str = "#{inspect(module)}.#{name}(#{Enum.map_join(values, ", ", &inspect/1)})"

      case run_beam_call(module, fun, values) do
        {:fail, _, _} ->
          {:fail, "#{description} (confirmed on BEAM; repro: `#{call_str}`)"}

        :ok ->
          {:partial, "#{description} (not confirmed on BEAM; left to Lean)"}
      end
    else
      _ -> entry
    end
  end

  defp confirm_on_beam(entry, _module), do: entry

  defp parse_counterexample_args(args_str) do
    # Format: `x = 0, y = -1` -> evaluate values safely only when pure literals
    parts = String.split(args_str, ~r/,\s+(?=[a-zA-Z_][a-zA-Z0-9_]*\s*=)/)

    values =
      Enum.reduce_while(parts, [], fn part, acc ->
        case String.split(part, " = ", parts: 2) do
          [_, val_str] ->
            try do
              {val, _} = Code.eval_string(val_str)
              {:cont, [val | acc]}
            rescue
              _ -> {:halt, :error}
            end

          _ ->
            {:halt, :error}
        end
      end)

    case values do
      :error -> :error
      list -> {:ok, Enum.reverse(list)}
    end
  end

  defp status("PROVED (SMT)"), do: :proved
  defp status("PASS (bounded)"), do: :pass
  defp status("PARTIAL"), do: :partial
  defp status("VACUOUS"), do: :vacuous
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
        for status <- [:proved, :pass, :vacuous, :partial, :skip], count = counts[status] do
          "#{count} #{label(status)}"
        end

      "Rosette: #{Enum.join(parts, ", ")} (LYNX_ROSETTE=verbose lists the laws)"
    end
  end

  defp label(:proved), do: "proved by SMT"
  defp label(:pass), do: "found no counterexample within its bounds"
  defp label(:vacuous), do: "vacuous (requires never satisfied)"
  defp label(:partial), do: "partly checked"
  defp label(:skip), do: "skipped"

  defp opt_int(opts, key, env, default) do
    case Keyword.fetch(opts, key) do
      {:ok, value} when is_integer(value) ->
        value

      :error ->
        case System.get_env(env) do
          nil -> default
          "" -> default
          str -> String.to_integer(str)
        end
    end
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, val), do: Map.put(map, key, val)

  defp flag(_name, nil), do: []
  defp flag(name, value), do: [name, Integer.to_string(value)]
end
