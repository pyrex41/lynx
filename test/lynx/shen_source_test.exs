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

                          (define sr.eval-call-with-facts
                            Files Module Name Args Context Fuel Facts ->
                              (sr.eval-call-original Files Module Name Args
                                [[scoped-return-facts Facts] | Context] Fuel))

                          (define sr.eval-call
                            Files Module Name Args Context Fuel ->
                              (if (<= Fuel 0) [blocked "fuel-exhausted"]
                                (sr.eval-call-fact (sr.scoped-fact Module Name Args Context)
                                  Files Module Name Args Context Fuel)))

                          (define sr.eval-call-fact
                            [found Value] _ "Erlang.erlang" "++" [_ _] _ _ -> [ok Value]
                            \\\\ A checked cases-erlang-order proof supplies the result of this total BIF.
                            [found Value] _ "Erlang.erlang" "=<" [_ _] _ _ -> [ok Value]
                            \\\\ Both outcomes are checked by cases-erlang-inequality.
                            [found Value] _ "Erlang.erlang" "/=" [_ _] _ _ -> [ok Value]
                            [found Value] _ "Erlang.erlang" "=:=" [_ _] _ _ -> [ok Value]
                            \\\\ These exact integer-operation returns were already proved in the
                            \\\\ lexically scoped return judgment; no certificate can supply them as
                            \\\\ assumptions. Preserve their actual results rather than re-evaluating
                            \\\\ symbolic operands.
                            [found Value] _ "Erlang.erlang" "bsr" [_ _] _ _ -> [ok Value]
                            [found Value] _ "Erlang.erlang" "band" [_ _] _ _ -> [ok Value]
                            [found Value] Files Module Name Args Context Fuel ->
                              (if (and (not (sr.runtime-builtin? Module Name (length Args)))
                                       (sr.has-def? Files Module Name (length Args)))
                                [ok Value]
                                (sr.eval-call-original Files Module Name Args Context Fuel))
                            _ Files Module Name Args Context Fuel ->
                              (sr.eval-call-original Files Module Name Args Context Fuel))
                          """
                          |> String.trim_trailing()

  @tag skip: not File.regular?(@lean_source)
  test "the checked return lookup and call authentication excerpt matches runtime.shen" do
    source = File.read!(@runtime)
    checked_source = @lean_source |> File.read!() |> extract_lean_source_constant()

    assert extract_fact_call_definitions(source) == @expected_lookup_source
    assert extract_fact_call_definitions(source) == checked_source
  end

  test "a source mutation fails the exact excerpt check" do
    source = File.read!(@runtime)
    assert extract_fact_call_definitions(source) == @expected_lookup_source

    mutated =
      String.replace(
        source,
        "[[scoped-return-facts Facts] | _]",
        "[[scoped-return-values Facts] | _]",
        global: false
      )

    assert extract_fact_call_definitions(mutated) != @expected_lookup_source
  end

  defp extract_fact_call_definitions(source) do
    start = "(define sr.return-fact\n"
    finish = "(define sr.eval-call-original\n"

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
      String.split(source, "public def runtimeScopedLookupSourceLines : List String := [",
        parts: 2
      )

    [block | _] = String.split(block_and_after, "\n]", parts: 2)

    Regex.scan(~r/^  "(.*)"[,]?$/m, block, capture: :all_but_first)
    |> Enum.map(&hd/1)
    |> Enum.map(&String.replace(&1, "\\\"", "\""))
    |> Enum.join("\n")
  end
end
