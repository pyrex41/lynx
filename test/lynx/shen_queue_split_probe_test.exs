defmodule Lynx.ShenQueueSplitProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "closed empty queue split is checked and rejects a false partition", context do
    {module, beam} = compile_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"queue_split_probe", beam)

    assert apply(module, :empty_split, [])

    reports =
      Lynx.verify(
        beam,
        [%{name: {:empty_split, []}, ensures: :empty_split, proof: "(returns (evaluate))"}],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "positive")
      )

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    refute apply(module, :false_empty_split, [])

    reports =
      Lynx.verify(
        beam,
        [
          %{
            name: {:false_empty_split, []},
            ensures: :false_empty_split,
            proof: "(returns (evaluate))"
          }
        ],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "negative")
      )

    assert reports != [] and Enum.any?(reports, &(&1.status == :error)),
           "false queue partition unexpectedly accepted: #{inspect(reports, pretty: true)}"
  end

  defp compile_probe(directory) do
    path = Path.join(directory, "queue_split_probe.erl")

    File.write!(
      path,
      """
      -module(queue_split_probe).
      -export([empty_split/0, false_empty_split/0]).
      empty_split() ->
          {Left, Right} = queue:split(0, {[], []}),
          queue:len(Left) =:= 0 andalso
              queue:to_list(Left) ++ queue:to_list(Right) =:= [].
      false_empty_split() ->
          {Left, Right} = queue:split(0, {[], []}),
          queue:len(Left) =:= 0 andalso
              queue:to_list(Left) ++ queue:to_list(Right) =:= [not_the_empty_list].
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile queue split probe: #{inspect(other)}")
    end
  end
end
