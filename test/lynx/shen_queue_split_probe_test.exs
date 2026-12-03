defmodule Lynx.ShenQueueSplitProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "symbolic front-element split is checked and rejects a false partition", context do
    {module, beam} = compile_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"queue_split_probe", beam)

    value = {:payload, make_ref()}
    assert apply(module, :front_element_split, [value])

    reports =
      Lynx.verify(
        beam,
        [
          %{
            name: {:front_element_split, [Lynx.var(:element)]},
            ensures: :front_element_split,
            proof: "(returns (evaluate))"
          }
        ],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir(context.tmp_dir, "positive")
      )

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    refute apply(module, :false_front_element_split, [value])

    reports =
      Lynx.verify(
        beam,
        [
          %{
            name: {:false_front_element_split, [Lynx.var(:element)]},
            ensures: :false_front_element_split,
            proof: "(returns (evaluate))"
          }
        ],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir(context.tmp_dir, "negative")
      )

    assert reports != [] and Enum.any?(reports, &(&1.status == :error)),
           "false queue partition unexpectedly accepted: #{inspect(reports, pretty: true)}"
  end

  defp debug_dir(fallback, label) do
    case System.get_env("LYNX_SHEN_QUEUE_DEBUG_DIR") do
      nil -> Path.join(fallback, label)
      root -> Path.join(root, label)
    end
  end

  defp compile_probe(directory) do
    path = Path.join(directory, "queue_split_probe.erl")

    File.write!(
      path,
      """
      -module(queue_split_probe).
      -export([front_element_split/1, false_front_element_split/1]).
      front_element_split(Element) ->
          {Left, Right} = queue:split(0, {[], [Element]}),
          queue:len(Left) =:= 0 andalso
              queue:to_list(Left) ++ queue:to_list(Right) =:= [Element].
      false_front_element_split(Element) ->
          {Left, Right} = queue:split(0, {[], [Element]}),
          queue:len(Left) =:= 0 andalso
              queue:to_list(Left) ++ queue:to_list(Right) =:= [wrong, Element].
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile queue split probe: #{inspect(other)}")
    end
  end
end
