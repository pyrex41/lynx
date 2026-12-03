defmodule Lynx.ShenZeroTimerFrontendTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @fixture "Shen/tests/fixtures/zero_timer_roundtrip.erl"
  @captured "Shen/tests/fixtures/zero_timer_roundtrip.json"

  @tag :tmp_dir
  test "OTP Core frontend preserves the captured zero-delay timer shape", context do
    {module, beam} = compile_fixture(@fixture)
    {:module, ^module} = :code.load_binary(module, String.to_charlist(@fixture), beam)
    assert Task.await(Task.async(fn -> apply(module, :run, []) end)) === true

    request_dir = Path.join(context.tmp_dir, "zero-timer-request")

    reports =
      Lynx.verify(
        beam,
        [%{name: {:timer_roundtrip, []}, reaches: :run, proof: "(zero-timer-roundtrip)"}],
        backend: :shen,
        cache: false,
        debug_dir: request_dir
      )

    request = request_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()
    expected = @captured |> File.read!() |> JSON.decode!()

    assert comparable_files(request["files"]) == comparable_files(expected["files"])

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    ensures = %{name: {:timer_roundtrip, []}, ensures: :run, proof: "(zero-timer-roundtrip)"}
    all_runs = Lynx.verify(beam, [ensures], backend: :shen, cache: false)

    assert all_runs != [] and Enum.all?(all_runs, &(&1.status == :ok)),
           inspect(all_runs, pretty: true)

    changed_source = Path.join(context.tmp_dir, "zero_timer_changed.erl")

    File.write!(changed_source, """
    -module(zero_timer_changed).
    -export([run/0]).
    run() ->
        Self = self(),
        erlang:send_after(1, Self, tick),
        receive tick -> false end.
    """)

    {_changed_module, changed_beam} = compile_fixture(changed_source)

    changed_reports =
      Lynx.verify(
        changed_beam,
        [%{name: {:timer_roundtrip, []}, reaches: :run, proof: "(zero-timer-roundtrip)"}],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "changed-goal")
      )

    assert Enum.any?(changed_reports, &(&1.status == :error)),
           "the original timer/goal proof must not verify against a changed timeout and result"
  end

  defp compile_fixture(source) do
    case :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile zero-timer fixture: #{inspect(other)}")
    end
  end

  defp comparable_files(files) do
    files
    |> Enum.map(fn file ->
      contents = Enum.reject(file["contents"], &(&1["kind"] == "theorem"))
      %{file | "file" => "fixture.erl", "contents" => contents}
    end)
    |> Enum.reject(&(&1["contents"] == []))
  end
end
