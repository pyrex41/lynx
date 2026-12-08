defmodule Lynx.Rosette.Server do
  @moduledoc false
  use GenServer

  # Keeps a single warm `racket rosette/falsifier.rkt --server` process alive
  # across `laws` blocks so Racket/Rosette startup is paid only once per run.

  @name __MODULE__

  def run(script, request, timeout_ms) when is_map(request) do
    pid = ensure_started!(script)

    try do
      GenServer.call(pid, {:run, request, timeout_ms}, timeout_ms + 5_000)
    catch
      :exit, {:timeout, _} ->
        GenServer.stop(pid, :normal)
        {:error, :timeout}

      :exit, reason ->
        {:error, {:exit, reason}}
    end
  end

  defp ensure_started!(script) do
    case Process.whereis(@name) do
      nil ->
        case GenServer.start(__MODULE__, script, name: @name) do
          {:ok, pid} -> pid
          {:error, {:already_started, pid}} -> pid
        end

      pid ->
        pid
    end
  end

  @impl true
  def init(script) do
    racket =
      System.find_executable("racket") ||
        raise "LYNX_ROSETTE is set, but `racket` is not on the PATH. " <>
                "Install Racket, then Rosette with `raco pkg install rosette`"

    port =
      Port.open({:spawn_executable, racket}, [
        :binary,
        :exit_status,
        :stderr_to_stdout,
        line: 65_536,
        args: [script, "--server"]
      ])

    {:ok, %{port: port, script: script}}
  end

  @impl true
  def handle_call({:run, request, timeout_ms}, _from, %{port: port} = state) do
    payload = JSON.encode!(request) <> "\n"
    Port.command(port, payload)

    case collect_lines(port, [], timeout_ms) do
      {:ok, lines} ->
        {:reply, {:ok, Enum.join(lines, "\n")}, state}

      {:error, reason} ->
        Port.close(port)
        {:stop, :normal, {:error, reason}, state}
    end
  end

  @impl true
  def terminate(_reason, %{port: port}) do
    if Port.info(port) != nil, do: Port.close(port)
    :ok
  end

  defp collect_lines(port, acc, timeout_ms) do
    receive do
      {^port, {:data, {:eol, "---END---"}}} ->
        {:ok, Enum.reverse(acc)}

      {^port, {:data, {:eol, line}}} ->
        collect_lines(port, [line | acc], timeout_ms)

      {^port, {:data, {:noeol, chunk}}} ->
        collect_lines(port, [chunk | acc], timeout_ms)

      {^port, {:exit_status, code}} ->
        {:error, {:exit_status, code, Enum.join(Enum.reverse(acc), "\n")}}
    after
      timeout_ms ->
        {:error, :timeout}
    end
  end
end
