defmodule Lynx.Shen.SourceTest do
  use ExUnit.Case, async: true

  @runtime Path.expand("../../Shen/shen/runtime.shen", __DIR__)
  @lean_source Path.expand("../../Lean/Lynx/Shen/ScopedReturnFacts.lean", __DIR__)

  @expected_lookup_source """
  (define sr.return-fact
    Module Name Args [[returns Module Name Args Value] | _] -> [found Value]
    Module Name Args [_ | More] -> (sr.return-fact Module Name Args More)
    _ _ _ [] -> missing)

  (define sr.scoped-fact
    Module Name Args [[scoped-return-facts Facts] | _] ->
      (sr.return-fact Module Name Args Facts)
    Module Name Args [_ | More] -> (sr.scoped-fact Module Name Args More)
    _ _ _ [] -> missing)
  """
  |> String.trim_trailing()

  @tag skip: not File.regular?(@lean_source)
  test "the checked restricted return lookup excerpt matches runtime.shen" do
    source = File.read!(@runtime)
    checked_source = @lean_source |> File.read!() |> extract_lean_source_constant()

    assert extract_lookup_definitions(source) == @expected_lookup_source
    assert extract_lookup_definitions(source) == checked_source
  end

  test "a source mutation fails the exact excerpt check" do
    source = File.read!(@runtime)
    assert extract_lookup_definitions(source) == @expected_lookup_source

    mutated =
      String.replace(
        source,
        "[[scoped-return-facts Facts] | _]",
        "[[scoped-return-values Facts] | _]",
        global: false
      )

    assert extract_lookup_definitions(mutated) != @expected_lookup_source
  end

  defp extract_lookup_definitions(source) do
    start = "(define sr.return-fact\n"
    finish = "(define sr.eval-call-with-facts\n"

    with {:ok, start_at} <- find_once(source, start),
         {:ok, finish_at} <- find_once(source, finish),
         true <- start_at < finish_at do
      source
      |> binary_part(start_at, finish_at - start_at)
      |> String.trim_trailing()
    else
      _ -> nil
    end
  end

  defp find_once(source, needle) do
    case :binary.matches(source, needle) do
      [{offset, _length}] -> {:ok, offset}
      _ -> :error
    end
  end

  defp extract_lean_source_constant(source) do
    [_before, block_and_after] =
      String.split(source, "public def runtimeScopedLookupSourceLines : List String := [", parts: 2)

    [block | _] = String.split(block_and_after, "\n]", parts: 2)

    Regex.scan(~r/^  "(.*)"[,]?$/m, block, capture: :all_but_first)
    |> Enum.map(&hd/1)
    |> Enum.join("\n")
  end
end
