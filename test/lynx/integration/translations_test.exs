defmodule Lynx.Integration.TranslationTest do
  use ExUnit.Case, async: true

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @translations_dir Path.expand("../../fixtures/translations", __DIR__)
  @higher_order_bridge Path.join(@translations_dir, "higher_order_apply_map_bridge.lean")

  for fixture <- Path.wildcard(Path.join(@translations_dir, "*.erl")) do
    @tag timeout: to_timeout(minute: 10)
    @tag :tmp_dir
    test "translates #{Path.basename(fixture)}", %{tmp_dir: tmp_dir} do
      check_translation(unquote(fixture), tmp_dir)
    end
  end

  defp check_translation(fixture, tmp_dir) do
    source = "../test/fixtures/translations/#{Path.basename(fixture)}"
    {module, core} = core(fixture, source)

    files = Lynx.Support.Fixtures.translate(source, module, core)

    assert %{"version" => "1.0", "files" => expected_files} =
             JSON.decode!(File.read!(Path.rootname(fixture) <> ".json"))

    assert length(files) == length(expected_files)

    for {left_file, right_file} <- Enum.zip(files, expected_files) do
      # OTP dependencies have version-specific source locations.
      {left_file, right_file} =
        if left_file["file"] == source do
          {left_file, right_file}
        else
          {without_spans(left_file), without_spans(right_file)}
        end

      left_file = Map.drop(left_file, ["file", "cache_key"])
      right_file = Map.drop(right_file, ["file", "cache_key"])
      assert left_file == right_file
    end

    debug = if Path.basename(fixture) == "higher_order.erl", do: :olean, else: :lean

    updates =
      Lynx.Commands.verify!(@lean_dir, files,
        check_source: true,
        debug_dir: tmp_dir,
        debug: debug
      )

    assert length(updates) == length(files)

    for {file, update} <- Enum.zip(files, updates) do
      assert %{status: :ok, module: module, time_ms: elapsed, diagnostics: []} = update
      assert module == file["module"]
      assert is_integer(elapsed) and elapsed >= 0
      left_file = File.read!(Path.join([tmp_dir | String.split(module, ".")]) <> ".lean")
      right_file = File.read!(Path.rootname(fixture) <> "." <> module <> ".lean")
      assert left_file == right_file
    end

    if Path.basename(fixture) == "higher_order.erl" do
      verify_higher_order_apply_bridge(tmp_dir)
    end
  end

  defp verify_higher_order_apply_bridge(tmp_dir) do
    assert {0, _output} =
             Lynx.Commands.lake(@lean_dir, [
               "build",
               "Lynx.Shen.ApplyMapListJson",
               "Lynx.Shen.ApplyMapList",
               "LynxTest.ShenApplyMapListJson",
               "LynxTest.ProofAudit"
             ])

    assert File.regular?(Path.join(tmp_dir, "Erlang/higher_order.olean"))
    assert File.regular?(Path.join(tmp_dir, "Erlang/program.olean"))

    bridge = Path.join(tmp_dir, "higher_order_apply_map_bridge.lean")
    File.cp!(@higher_order_bridge, bridge)

    {output, status} =
      System.cmd(
        "lake",
        ["--dir", @lean_dir, "env", "lean", "-R", tmp_dir, bridge],
        env: [{"LEAN_PATH", tmp_dir}],
        stderr_to_stdout: true
      )

    assert status == 0, output
  end

  defp without_spans(value) when is_map(value) do
    value
    |> Map.delete("span")
    |> Map.new(fn {key, value} -> {key, without_spans(value)} end)
  end

  defp without_spans(value) when is_list(value),
    do: Enum.map(value, &without_spans/1)

  defp without_spans(value), do: value

  defp core(fixture, source) do
    assert {:ok, module, beam} =
             :compile.file(String.to_charlist(fixture), [
               :binary,
               :debug_info,
               :return_errors,
               {:source, String.to_charlist(source)}
             ])

    assert {:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} =
             :beam_lib.chunks(beam, [:debug_info])

    assert {:ok, core} = backend.debug_info(:core_v1, module, data, [])
    {module, core}
  end
end
