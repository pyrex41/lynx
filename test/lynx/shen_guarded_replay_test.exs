defmodule Lynx.ShenGuardedReplayTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "a definitely true named premise guards a single-root replay", context do
    {beam, source} = compile_guarded_module(context.tmp_dir)

    {:module, :shen_guarded_replay} =
      :code.load_binary(:shen_guarded_replay, String.to_charlist(source), beam)

    assert apply(:shen_guarded_replay, :premise, []) === true
    assert apply(:shen_guarded_replay, :run, []) === true

    certificate = self_roundtrip_certificate()
    law = %{name: {:guarded_replay, []}, requires: :premise, reaches: :run, proof: certificate}
    debug_dir = Path.join(context.tmp_dir, "true-premise")

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir
      )

    theorem = request_theorem(debug_dir)

    assert %{
             "name" => "guarded_replay",
             "requires" => %{"name" => "premise"},
             "reaches" => %{"name" => "run", "purity" => "concurrent"},
             "proof" => %{"source" => ^certificate}
           } = theorem

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert File.exists?(source)
  end

  @tag :tmp_dir
  test "a definitely false named premise uses the closed vacuous proof", context do
    {beam, source} = compile_guarded_module(context.tmp_dir)

    {:module, :shen_guarded_replay} =
      :code.load_binary(:shen_guarded_replay, String.to_charlist(source), beam)

    assert apply(:shen_guarded_replay, :false_premise, []) === false

    law = %{
      name: {:guarded_vacuous, []},
      requires: :false_premise,
      reaches: :run,
      proof: "(closed-root-vacuous)"
    }

    debug_dir = Path.join(context.tmp_dir, "false-premise")

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir
      )

    theorem = request_theorem(debug_dir)

    assert %{
             "name" => "guarded_vacuous",
             "requires" => %{"name" => "false_premise"},
             "reaches" => %{"name" => "run", "purity" => "concurrent"},
             "proof" => %{"source" => "(closed-root-vacuous)"}
           } = theorem

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  defp compile_guarded_module(dir) do
    source = Path.join(dir, "guarded_replay.erl")

    File.write!(source, """
    -module(shen_guarded_replay).
    -export([premise/0, false_premise/0, run/0]).

    premise() ->
        true.

    false_premise() ->
        false.

    run() ->
        self() ! hello,
        receive hello -> true end.
    """)

    {:ok, :shen_guarded_replay, beam} =
      :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])

    {beam, source}
  end

  defp request_theorem(debug_dir) do
    request = debug_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()

    request["files"]
    |> Enum.flat_map(& &1["contents"])
    |> Enum.find(&(&1["kind"] == "theorem"))
  end

  defp self_roundtrip_certificate do
    trace =
      [
        replay_event("self", "0"),
        replay_event("send", "0", "0", replay_atom("hello")),
        replay_event("handle", "0", "0", replay_atom("hello")),
        replay_event("receive", "0", replay_atom("hello")),
        replay_event("exit", "0", replay_atom("true"))
      ]

    "(single-root-replay (ja (#{Enum.join(trace, " ")})))"
  end

  defp replay_event(name, index),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}")))|)

  defp replay_event(name, index, payload),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}") #{payload}))|)

  defp replay_event(name, index, process, payload),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}") (ji "#{process}") #{payload}))|)

  defp replay_step(index, event),
    do: ~s|(jo (("index" (ji "#{index}")) ("event" #{event})))|

  defp replay_atom(value), do: ~s|(ja ("atom" "#{value}"))|
end
